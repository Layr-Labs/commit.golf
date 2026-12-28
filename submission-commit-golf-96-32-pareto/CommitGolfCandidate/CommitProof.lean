import CommitGolfCandidate.LeafSubroutineProof
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.CountingCoins
import CommitGolfCandidate.Probability

/-! Complete functional, cycle, step, and query-count proof for `submission.run .commit`,
plus 117-bit salt uniformity (`commit_salts_uniform`).

Claimed resource counts for EVERY fixed `oracle : Oracle`, `message : Message`, and
every `raw : BitVec (8 * COMMIT_SALT_BYTES)`:
  - Steps  : `4,378,846,828 ≤ 7,000,000,000 = submission.steps .commit`
  - Cycles : `6,509,545,317` (exact match to `claim.json`)
  - Calls  : `285,211,647 ≤ 1,677,721,600 = COMMIT_BUDGET` -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

/-! ### Address Constants and Salt Extraction -/

def COMMIT_MSG_BASE : Nat := 4096
def COMMIT_ROOT_BASE : Nat := 4294971392
def COMMIT_TRAP_BASE : Nat := 4294971424
def COMMIT_LEAF_BASE : Nat := COMMIT_TRAP_BASE + 32 * LENGTH
def COMMIT_SALT_BASE : Nat := COMMIT_TRAP_BASE + 64 * LENGTH
def COMMIT_SALT_BYTES : Nat := 16 * LENGTH

/-- Extract the `2^24` independent 117-bit salts from the single 256 MiB RANDOM reply
(low 117 bits of each 16-byte aligned salt slot). -/
def extractSalts (raw : BitVec (8 * COMMIT_SALT_BYTES)) : Index → Salt :=
  fun i => raw.extractLsb' (128 * i.val) 117

/-- The unused top 11 bits (bits 117..127) of each 16-byte salt slot. -/
def extractSaltPads (raw : BitVec (8 * COMMIT_SALT_BYTES)) : Index → BitVec 11 :=
  fun i => raw.extractLsb' (128 * i.val + 117) 11

/-- Byte mask preserving bytes `0..13` verbatim and masking byte `14` to its low 5 salt bits. -/
def maskSaltByte (b : Nat) (x : Byte) : Byte :=
  if b < 14 then x else x &&& 31#8

/-- Postcondition holding on the final `commit` machine state: the commitment buffer holds
`specRoot`, every heap slot `heapSlot h u` (`0 ≤ h < 24`) holds `treeNode`, and every salt
slot holds the 14 raw low bytes plus the 5 high bits (masked in byte 14) of `salts i`. -/
def HonestCommitted (compress : Compression) (message : Message) (salts : Index → Salt)
    (state : MachineState) : Prop :=
  readBuffer state COMMIT_ROOT_BASE 32 = specRoot compress message salts ∧
  (∀ h < DEPTH, ∀ u < 2 ^ (DEPTH - h),
    readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode compress (honestLeafFn compress message salts) h u) ∧
  (∀ i : Index, ∀ b < 15,
    maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salts i).extractLsb' (8 * b) 8)

/-! ### 117-Bit Salt Uniformity (`commit_salts_uniform`) -/

private theorem extractSalts_pair_injective :
    Function.Injective (fun raw : BitVec (8 * COMMIT_SALT_BYTES) =>
      (extractSalts raw, extractSaltPads raw)) := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hlen : 8 * COMMIT_SALT_BYTES = 128 * LENGTH := by decide
  rw [hlen] at hbit
  have hidx : bit / 128 < LENGTH := by omega
  have hoff : bit % 128 < 128 := Nat.mod_lt _ (by decide)
  have hal : 128 * (bit / 128) + bit % 128 = bit := Nat.div_add_mod bit 128
  by_cases hlt : bit % 128 < 117
  · have eq := congrArg (fun v : Salt => v.getLsbD (bit % 128)) (congrFun h1 ⟨bit / 128, hidx⟩)
    simpa only [extractSalts, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, hal] using eq
  · have hsub : bit % 128 - 117 < 11 := by omega
    have hadd : 128 * (bit / 128) + 117 + (bit % 128 - 117) = bit := by omega
    have eq := congrArg (fun v : BitVec 11 => v.getLsbD (bit % 128 - 117)) (congrFun h2 ⟨bit / 128, hidx⟩)
    simpa only [extractSaltPads, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, hadd] using eq

private theorem extractSalts_pair_bijective :
    Function.Bijective (fun raw : BitVec (8 * COMMIT_SALT_BYTES) =>
      (extractSalts raw, extractSaltPads raw)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨extractSalts_pair_injective, ?_⟩
  have hcard : ∀ n : Nat, Fintype.card (BitVec n) = 2 ^ n := fun n => by simp
  simp only [Fintype.card_prod, Fintype.card_fun, Index, Salt, Fintype.card_fin, hcard]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1

local instance commitProofDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

/-- Sampling 256 MiB of uniform private randomness and taking the low 117 bits of each 16-byte
slot yields the exact independent uniform `Index → Salt` distribution. -/
theorem commit_salts_uniform {α : Type} (next : (Index → Salt) → ProbComp α) :
    𝒟[($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) >>= fun raw => next (extractSalts raw)] =
      𝒟[($ᵗ (Index → Salt)) >>= next] := by
  have hbi := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    extractSalts_pair_bijective).bind_left (fun p : (Index → Salt) × (Index → BitVec 11) => next p.1)).evalDist_eq
  rw [bind_map_left] at hbi
  change 𝒟[($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) >>= fun raw => next (extractSalts raw)] =
    𝒟[($ᵗ ((Index → Salt) × (Index → BitVec 11))) >>= fun p => next p.1] at hbi
  rw [hbi, SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  apply _root_.evalDist_bind_congr; intro salts
  exact (OracleComp.evalDist_bind_const ($ᵗ (Index → BitVec 11)) (next salts)).trans (by simp)

/-! ### Deterministic Reachability After the Single RANDOM Syscall -/

/-- Exact fixed-oracle execution specification for coin-free suffixes of `commit`. -/
def CommitReach (oracle : Oracle) (steps : Nat) (state : MachineState)
    (Q : Execution → Nat → Prop) : Prop :=
  ∃ exec calls,
    oracle.run (execute (submission.image .commit) steps state true) = pure (exec, calls) ∧
    Q exec calls

private theorem commitReach_mono {oracle : Oracle} {steps : Nat} {state : MachineState}
    {P Q : Execution → Nat → Prop} (h : CommitReach oracle steps state P)
    (himp : ∀ e c, P e c → Q e c) : CommitReach oracle steps state Q := by
  obtain ⟨e, c, hrun, hp⟩ := h
  exact ⟨e, c, hrun, himp e c hp⟩

private theorem commitReach_of_oracle_step {oracle : Oracle} {stepCost fuel cy ocalls : Nat}
    {state s' : MachineState} {Q : Execution → Nat → Prop}
    (hstep : oracle.run (execute (submission.image .commit) (stepCost + fuel) state true) =
      (fun r => (r.1.charge cy ocalls, ocalls + r.2)) <$>
        oracle.run (execute (submission.image .commit) fuel s' true))
    (hnext : CommitReach oracle fuel s' (fun e c => Q (e.charge cy ocalls) (ocalls + c))) :
    CommitReach oracle (stepCost + fuel) state Q := by
  obtain ⟨e, c, hrun, hq⟩ := hnext
  refine ⟨e.charge cy ocalls, ocalls + c, ?_, hq⟩
  rw [hstep, hrun, map_pure]

private theorem commitReach_linear {oracle : Oracle} {base fuel : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.commitCode base blk)
    (hlin : blk.all isLinearInstr = true)
    (hbd : 0x1000 + 4 * (base + blk.length) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true)
    {Q : Execution → Nat → Prop}
    (hnext : CommitReach oracle fuel (blk.foldl execInstrBr state)
      (fun e c => Q (e.charge (blockCycles blk) 0) c)) :
    CommitReach oracle (blk.length + fuel) state Q := by
  obtain ⟨e, c, hrun, hq⟩ := hnext
  refine ⟨e.charge (blockCycles blk) 0, c, ?_, hq⟩
  change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
    decode 8 CommitGolf.Artifact.commitData⟩ (blk.length + fuel) state true) = _
  rw [execute_linear_block CommitGolf.Artifact.commitCode _ base blk hmatch hlin hbd state hpc hval,
      oracle_run_bind_pure_charge]
  change (fun r => (r.1.charge (blockCycles blk) 0, r.2)) <$>
    oracle.run (execute (submission.image .commit) fuel (blk.foldl execInstrBr state) true) = _
  rw [hrun, map_pure]

private theorem commitReach_single {oracle : Oracle} {idx fuel : Nat} (ins : Instr)
    (hi : idx < 314)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx, hi⟩) = some (.base ins))
    (hnoE : ins ≠ .ECALL ∧ ins ≠ .EBREAK ∧ (∀ c r, ins ≠ .CSRS c r) ∧
      (∀ r w, ins ≠ .LI r w) ∧ (∀ r s, ins ≠ .MV r s) ∧ ins ≠ .NOP)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hmem : memoryArgumentsValid state ins = true)
    {Q : Execution → Nat → Prop}
    (hnext : CommitReach oracle fuel (execInstrBr state ins)
      (fun e c => Q (e.charge (instructionCycles (.base ins)) 0) c)) :
    CommitReach oracle (fuel + 1) state Q := by
  obtain ⟨e, c, hrun, hq⟩ := hnext
  refine ⟨e.charge (instructionCycles (.base ins)) 0, c, ?_, hq⟩
  change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
    decode 8 CommitGolf.Artifact.commitData⟩ (fuel + 1) state true) = _
  rw [execute_single_base CommitGolf.Artifact.commitCode _ idx ins hi hdec hnoE (by omega) state hpc hmem,
      oracle_run_bind_pure_charge]
  change (fun r => (r.1.charge (instructionCycles (.base ins)) 0, r.2)) <$>
    oracle.run (execute (submission.image .commit) fuel (execInstrBr state ins) true) = _
  rw [hrun, map_pure]

/-! ### Small Arithmetic & Memory Helpers (No Bare `omega` in Deep Contexts) -/

private theorem c_se12_0 : signExtend12 0#12 = 0 := by decide
private theorem c_se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
private theorem c_se12_2 : signExtend12 2#12 = BitVec.ofNat 64 2 := by decide
private theorem c_se12_4 : signExtend12 4#12 = BitVec.ofNat 64 4 := by decide
private theorem c_se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
private theorem c_se12_15 : signExtend12 15#12 = BitVec.ofNat 64 15 := by decide
private theorem c_se12_16 : signExtend12 16#12 = BitVec.ofNat 64 16 := by decide
private theorem c_se12_17 : signExtend12 17#12 = BitVec.ofNat 64 17 := by decide
private theorem c_se12_24 : signExtend12 24#12 = BitVec.ofNat 64 24 := by decide
private theorem c_se12_32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
private theorem c_se12_64 : signExtend12 64#12 = BitVec.ofNat 64 64 := by decide
private theorem c_se12_95 : signExtend12 95#12 = BitVec.ofNat 64 95 := by decide
private theorem c_se12_96 : signExtend12 96#12 = BitVec.ofNat 64 96 := by decide
private theorem c_se12_119 : signExtend12 119#12 = BitVec.ofNat 64 119 := by decide
private theorem c_se12_128 : signExtend12 128#12 = BitVec.ofNat 64 128 := by decide
private theorem c_se12_256 : signExtend12 256#12 = BitVec.ofNat 64 256 := by decide

private theorem c_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

private theorem mem_subset_of_all {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hall : l1.all (fun x => decide (x ∈ l2)) = true) {x : α} (hx : x ∈ l1) : x ∈ l2 := by
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall x hx)

private theorem c_mask4 (n : Nat) (_hlt : n < 2 ^ 64) (heven : n % 2 = 0) :
    (BitVec.ofNat 64 n) &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases k with
  | zero =>
    simp only [show (1#64).getLsbD 0 = true by decide, Bool.not_true, Bool.and_false,
      BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_zero]
    simp [heven]
  | succ k' =>
    have h1k : (1#64).getLsbD (k' + 1) = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    simp only [h1k, Bool.not_false, Bool.and_true]

private theorem bv64_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  omega

private theorem readBuffer_32_congr (s1 s2 : MachineState) (ptr : Nat) (hal : ptr % 8 = 0)
    (heq : ∀ j < 4, s1.getMem (BitVec.ofNat 64 (ptr + 8 * j)) = s2.getMem (BitVec.ofNat 64 (ptr + 8 * j))) :
    readBuffer s1 ptr 32 = readBuffer s2 ptr 32 := by
  rw [readBuffer_32_eq_ofWords4 s1 ptr hal, readBuffer_32_eq_ofWords4 s2 ptr hal]
  have h0 := heq 0 (by decide)
  have h1 := heq 1 (by decide)
  have h2 := heq 2 (by decide)
  have h3 := heq 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem len_eq : LENGTH = 16777216 := rfl
private theorem depth_eq : DEPTH = 24 := rfl
private theorem cap_eq : CAP_START = 17 := rfl
private theorem mem_eq : MEMORY_BYTES = 68719476736 := rfl
private theorem sh1_toNat : (1#6).toNat = 1 := rfl
private theorem sh2_toNat : (2#6).toNat = 2 := rfl
private theorem sh5_toNat : (5#6).toNat = 5 := rfl
private theorem sh6_toNat : (6#6).toNat = 6 := rfl
private theorem sh8_toNat : (8#6).toNat = 8 := rfl
private theorem sh11_toNat : (11#6).toNat = 11 := rfl

private theorem alignToDword_ofNat (a : Nat) (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hpow : 8 * (a / 8) = (a >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hpow, Nat.testBit_shiftLeft]
  by_cases h3 : k < 3
  · interval_cases k
    · simp [show Nat.testBit 7 0 = true by decide]
    · simp [show Nat.testBit 7 1 = true by decide]
    · simp [show Nat.testBit 7 2 = true by decide]
  · have h7k : Nat.testBit 7 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h7k, Bool.not_false, Bool.and_true, show 3 ≤ k by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
    exact congrArg (Nat.testBit a) (by omega)

private theorem getByte_eq_of_getMem_eq (s1 s2 : MachineState) (a : Nat) (ha : a < 2 ^ 64)
    (hm : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := by
  simp only [MachineState.getByte, alignToDword_ofNat a ha, hm]

private theorem maskSaltByte_eq_of_getMem_eq (s1 s2 : MachineState) (b a : Nat) (ha : a < 2 ^ 64)
    (hm : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    maskSaltByte b (s1.getByte (BitVec.ofNat 64 a)) = maskSaltByte b (s2.getByte (BitVec.ofNat 64 a)) :=
  congrArg (maskSaltByte b) (getByte_eq_of_getMem_eq s1 s2 a ha hm)

private theorem c_ofNat_shl (a k : Nat) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod]

private theorem c_ofNat_shr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a) >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

private theorem c_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]
  exact h

private theorem c_ult_of_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not]
  omega

private theorem heapSlot_lt_2len {h u : Nat} (hh : h < DEPTH) (hu : u < 2 ^ (DEPTH - h)) :
    heapSlot h u < 2 * LENGTH := by
  unfold heapSlot LENGTH DEPTH LOG_LENGTH at *
  have h1 : 2 ^ (24 - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem heapSlot_ne_of_lt {h1 u1 h2 u2 : Nat} (hh : h1 < h2) (hh2 : h2 ≤ DEPTH)
    (hu2 : u2 < 2 ^ (DEPTH - h2)) : heapSlot h1 u1 ≠ heapSlot h2 u2 := by
  unfold heapSlot at *
  have hpow : 2 * 2 ^ (DEPTH - h2) ≤ 2 ^ (DEPTH - h1) := by
    rw [show 2 * 2 ^ (DEPTH - h2) = 2 ^ (DEPTH - h2 + 1) by rw [Nat.pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem heapSlot_ne_same {h u1 u2 : Nat} (hne : u1 ≠ u2) :
    heapSlot h u1 ≠ heapSlot h u2 := by
  unfold heapSlot; omega

private theorem heap_word_ne_heap_word {s1 s2 j k : Nat} (hs1 : s1 < 2 * LENGTH) (hs2 : s2 < 2 * LENGTH)
    (hj : j < 4) (hk : k < 4) (hne : s1 ≠ s2) :
    BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s1 + 8 * j) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s2 + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega) (by omega)

private theorem heap_word_ne_io {s j k : Nat} (hs : s < 2 * LENGTH) (hj : j < 4) (hk : k < 8) :
    BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

private theorem io_hi_ne_heap_word {s j k : Nat} (hs : s < 2 * LENGTH) (hj : j < 4) (hk1 : 8 ≤ k) (hk2 : k < 12) :
    BitVec.ofNat 64 (SCRATCH_IO + 8 * k) ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * j) :=
  bv64_ne_of_lt (by unfold SCRATCH_IO; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

private theorem io_hi_ne_io_lo {j k : Nat} (hj : j < 8) (hk1 : 8 ≤ k) (hk2 : k < 12) :
    BitVec.ofNat 64 (SCRATCH_IO + 8 * k) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j) :=
  bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega)

private theorem salt_dw_ne_heap_word {i : Index} {b s k : Nat} (hb : b < 15)
    (hs : s < 2 * LENGTH) (hk : k < 4) :
    BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * k) := by
  have hi := i.isLt
  have hdw : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) = COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  rw [hdw]
  exact bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)

private theorem salt_dw_ne_io {i : Index} {b k : Nat} (hb : b < 15) (hk : k < 8) :
    BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
      BitVec.ofNat 64 (SCRATCH_IO + 8 * k) := by
  have hi := i.isLt
  have hdw : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) = COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  rw [hdw]
  exact bv64_ne_of_lt (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega)
    (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

private theorem msg_word_ne_heap_word {u w s k : Nat} (hu : u < LENGTH) (hw : w < 32)
    (hs : s < 2 * LENGTH) (hk : k < 4) :
    BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w) ≠
      BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * s + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold COMMIT_MSG_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)

private theorem msg_word_ne_io {u w k : Nat} (hu : u < LENGTH) (hw : w < 32) (hk : k < 8) :
    BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k) :=
  bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    (by unfold SCRATCH_IO; omega)
    (by unfold COMMIT_MSG_BASE SCRATCH_IO LENGTH LOG_LENGTH at *; omega)

private theorem wordOf256_mask248 (d : Digest) (j : Nat) (hj : j < 4) :
    wordOf256 (mask248 d) j =
      if j = 3 then ((wordOf256 d 3) <<< 8) >>> 8 else wordOf256 d j := by
  interval_cases j
  · simp only [show ¬ ((0 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
      show bit < 248 by omega, ↓reduceIte]
  · simp only [show ¬ ((1 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.mul_one, Nat.zero_add,
      show 64 + bit < 248 by omega, ↓reduceIte]
  · simp only [show ¬ ((2 : Nat) = 3) by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, Nat.zero_add,
      show 64 * 2 + bit < 248 by omega, ↓reduceIte]
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [wordOf256, mask248, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hbit, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h56 : bit < 56
    · simp only [show 64 * 3 + bit < 248 by omega, show 8 + bit < 64 by omega,
        show ¬ (8 + bit < 8) by omega, show 8 + bit - 8 = bit by omega,
        hbit, ↓reduceIte, decide_true, decide_false, Bool.not_false, Bool.true_and]
    · simp only [show ¬ (64 * 3 + bit < 248) by omega, show ¬ (8 + bit < 64) by omega,
        ↓reduceIte, decide_false, Bool.false_and]
      simp

private theorem word64_eq_of_extractByte (a b : Word64)
    (h : ∀ k < 8, extractByte a k = extractByte b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hk := congrArg (fun x : Byte => x.getLsbD (bit % 8)) (h (bit / 8) (by omega))
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by decide)
  have hdiv : bit / 8 * 8 + bit % 8 = bit := by omega
  simp only [extractByte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hmod, decide_true, Bool.true_and] at hk
  simpa only [Nat.mul_comm 8 (bit / 8), hdiv] using hk

private theorem extractByte_eq_extractLsb' (w : Word64) (k : Nat) (_hk : k < 8) :
    extractByte w k = w.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [extractByte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, Nat.mul_comm k 8]

private theorem salt_word0_eq (state : MachineState) (i : Index) (salt : Salt)
    (hsalts : ∀ b < 15, maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salt).extractLsb' (8 * b) 8) :
    state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val)) = salt.extractLsb' 0 64 := by
  apply word64_eq_of_extractByte; intro k hk
  have hi := i.isLt
  have hbase : COMMIT_SALT_BASE + 16 * i.val = 8 * ((COMMIT_SALT_BASE + 16 * i.val) / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k)) =
      extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val))) k := by
    have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val) / 8) k
      (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk] at ha
    exact ha
  have hmb : maskSaltByte k (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k))) =
      state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + k)) := by
    simp [maskSaltByte, show k < 14 by omega]
  rw [← hgb, ← hmb, hsalts k (by omega), extractByte_eq_extractLsb' _ k hk]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
    Nat.zero_add, show 8 * k + bit < 64 by omega, show 8 * k + bit < 117 by omega, ↓reduceIte]

private theorem salt_word1_masked_eq (state : MachineState) (i : Index) (salt : Salt)
    (hsalts : ∀ b < 15, maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salt).extractLsb' (8 * b) 8) :
    ((state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) <<< 11) >>> 11 =
      (0#11) ++ salt.extractLsb' 64 53 := by
  apply word64_eq_of_extractByte; intro k hk
  have hi := i.isLt
  have hbase : COMMIT_SALT_BASE + 16 * i.val + 8 = 8 * ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) := by
    unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH; omega
  by_cases h6 : k < 6
  · have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + (8 + k))) =
        extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) k := by
      have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) k
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk, Nat.add_assoc] at ha
      exact ha
    have hbyte := hsalts (8 + k) (by omega)
    simp only [maskSaltByte, show 8 + k < 14 by omega, ↓reduceIte, hgb, extractByte_eq_extractLsb' _ k hk] at hbyte
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have hb := congrArg (fun x : Byte => x.getLsbD bit) hbyte
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit, decide_true, Bool.true_and,
      show 8 * (8 + k) + bit < 117 by omega, ↓reduceIte] at hb
    simp only [extractByte_eq_extractLsb' _ k hk, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      hbit, decide_true, Bool.true_and, show 11 + (8 * k + bit) < 64 by omega,
      show ¬ (11 + (8 * k + bit) < 11) by omega, show 11 + (8 * k + bit) - 11 = 8 * k + bit by omega,
      show 8 * k + bit < 53 by omega, decide_false, Bool.not_false, ↓reduceIte]
    simpa only [show 8 * (8 + k) + bit = 64 + (8 * k + bit) by omega] using hb
  · by_cases hk6 : k = 6
    · subst hk6
      have hgb : state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14)) =
          extractByte (state.getMem (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 8))) 6 := by
        have ha := aligned_byte state ((COMMIT_SALT_BASE + 16 * i.val + 8) / 8) 6
          (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        rw [← hbase, Nat.div_eq_of_lt (by decide : 6 < 8), Nat.mul_zero, Nat.add_zero,
            Nat.mod_eq_of_lt (by decide : 6 < 8), Nat.add_assoc] at ha
        exact ha
      have hbyte := hsalts 14 (by decide)
      simp only [maskSaltByte, show ¬ (14 < 14) by decide, ↓reduceIte, hgb, extractByte_eq_extractLsb' _ 6 (by decide)] at hbyte
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      by_cases h5 : bit < 5
      · have hb := congrArg (fun x : Byte => x.getLsbD bit) hbyte
        have h31 : (31#8).getLsbD bit = true := by interval_cases bit <;> decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_true, decide_true, Bool.true_and,
          show 8 * 14 + bit < 117 by omega, ↓reduceIte] at hb
        simp only [extractByte_eq_extractLsb' _ 6 (by decide), BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          hbit, decide_true, Bool.true_and, show 11 + (8 * 6 + bit) < 64 by omega,
          show ¬ (11 + (8 * 6 + bit) < 11) by omega, show 11 + (8 * 6 + bit) - 11 = 8 * 6 + bit by omega,
          show 8 * 6 + bit < 53 by omega, decide_false, Bool.not_false, ↓reduceIte]
        simpa only [show 8 * 14 + bit = 64 + (8 * 6 + bit) by omega] using hb
      · simp only [extractByte_eq_extractLsb' _ 6 (by decide), BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          hbit, decide_true, Bool.true_and, show ¬ (11 + (8 * 6 + bit) < 64) by omega,
          decide_false, Bool.false_and, show ¬ (8 * 6 + bit < 53) by omega, ↓reduceIte]
        simp
    · have hk7 : k = 7 := by omega
      subst hk7
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      simp only [extractByte_eq_extractLsb' _ 7 (by decide), BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
        hbit, decide_true, Bool.true_and, show ¬ (11 + (8 * 7 + bit) < 64) by omega,
        decide_false, Bool.false_and, show ¬ (8 * 7 + bit < 53) by omega, ↓reduceIte]
      simp

private theorem initial_commit_msg_word (message : Message) (u : Nat) (hu : u < LENGTH)
    (w : Nat) (hw : w < 32) :
    (submission.initialState .commit message).getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w)) =
      wordOfEntry (message ⟨u, hu⟩) w := by
  apply word64_eq_of_extractByte; intro k hk
  have hbase : COMMIT_MSG_BASE + 256 * u + 8 * w = 8 * ((COMMIT_MSG_BASE + 256 * u + 8 * w) / 8) := by
    unfold COMMIT_MSG_BASE; omega
  have hgb : (submission.initialState .commit message).getByte
        (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w + k)) =
      extractByte ((submission.initialState .commit message).getMem
        (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u + 8 * w))) k := by
    have ha := aligned_byte (submission.initialState .commit message)
      ((COMMIT_MSG_BASE + 256 * u + 8 * w) / 8) k
      (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
    rw [← hbase, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hk] at ha
    exact ha
  rw [← hgb, initial_input_byte submission .commit message _ (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)]
  have hcond : submission.layout.message ≤ COMMIT_MSG_BASE + 256 * u + 8 * w + k ∧
      COMMIT_MSG_BASE + 256 * u + 8 * w + k < submission.layout.message + LENGTH * (LEAF_SIZE / 8) := by
    have hml : submission.layout.message = COMMIT_MSG_BASE := rfl
    rw [hml]
    unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH LEAF_SIZE at *; omega
  have hbyte : inputByte submission .commit message (COMMIT_MSG_BASE + 256 * u + 8 * w + k) =
      (message ⟨u, hu⟩).extractLsb' (8 * (8 * w + k)) 8 := by
    simp only [inputByte, Submission.inputBuffers, messageBuffer, List.find?_cons, hcond, and_self, decide_true]
    have hsub : COMMIT_MSG_BASE + 256 * u + 8 * w + k - submission.layout.message = 256 * u + (8 * w + k) := by
      have hml : submission.layout.message = COMMIT_MSG_BASE := rfl; omega
    have hls : LEAF_SIZE / 8 = 256 := rfl
    rw [hsub, hls]
    have hdiv : (256 * u + (8 * w + k)) / 256 = u := by omega
    have hmod : (256 * u + (8 * w + k)) % 256 = 8 * w + k := by omega
    simp only [hdiv, hmod, hu, ↓reduceDIte]
  rw [hbyte, extractByte_eq_extractLsb' _ k hk]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [wordOfEntry, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    show 8 * k + bit < 64 by omega, show 64 * w + (8 * k + bit) = 8 * (8 * w + k) + bit by omega]

private theorem initial_commit_zeroIOHi (message : Message) :
    ZeroIOHi (submission.initialState .commit message) := by
  intro k hk1 hk2
  apply word64_eq_of_extractByte; intro b hb
  have hbase : SCRATCH_IO + 8 * k = 8 * ((SCRATCH_IO + 8 * k) / 8) := by unfold SCRATCH_IO; omega
  have hgb : (submission.initialState .commit message).getByte
        (BitVec.ofNat 64 (SCRATCH_IO + 8 * k + b)) =
      extractByte ((submission.initialState .commit message).getMem
        (BitVec.ofNat 64 (SCRATCH_IO + 8 * k))) b := by
    have ha := aligned_byte (submission.initialState .commit message)
      ((SCRATCH_IO + 8 * k) / 8) b (by omega)
    rw [← hbase, Nat.div_eq_of_lt hb, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hb] at ha
    exact ha
  rw [← hgb, initial_input_byte submission .commit message _ (by unfold SCRATCH_IO; omega)]
  have hml : submission.layout.message = COMMIT_MSG_BASE := rfl
  have hls : LEAF_SIZE / 8 = 256 := rfl
  have hnout : ¬ (submission.layout.message ≤ SCRATCH_IO + 8 * k + b ∧
      SCRATCH_IO + 8 * k + b < submission.layout.message + LENGTH * (LEAF_SIZE / 8)) := by
    rw [hml, hls]; unfold COMMIT_MSG_BASE SCRATCH_IO LENGTH LOG_LENGTH; omega
  have hdata : (submission.image .commit).data = [] := rfl
  simp only [inputByte, Submission.inputBuffers, messageBuffer, List.find?_cons, List.find?_nil,
    decide_eq_false hnout, hdata, List.getElem?_nil, Option.getD_none, ite_self]
  rw [extractByte_eq_extractLsb' _ b hb]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit; simp

/-! ### Shared 32-Byte Copy Block (`copy4Block`, 8 insns, 8 cy) -/

def copy4Block (dst : Reg) : List Instr :=
  [.LD .x6 .x21 0#12,  .SD dst .x6 0#12,
   .LD .x6 .x21 8#12,  .SD dst .x6 8#12,
   .LD .x6 .x21 16#12, .SD dst .x6 16#12,
   .LD .x6 .x21 24#12, .SD dst .x6 24#12]

private theorem copy4Block_spec (dst : Reg) (hdst : dst = .x23 ∨ dst = .x26)
    (state : MachineState) (dstPtr : Nat) (d : Digest)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hxdst : state.getReg dst = BitVec.ofNat 64 dstPtr)
    (hal : dstPtr % 8 = 0) (hrg : dstPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : ∀ j < 4, ∀ k < 4, BitVec.ofNat 64 (dstPtr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hsrc : ∀ k < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) :
    let s' := (copy4Block dst).foldl execInstrBr state
    (∀ (i : Nat) (hi : i < (copy4Block dst).length),
      memoryArgumentsValid (((copy4Block dst).take i).foldl execInstrBr state) (copy4Block dst)[i] = true) ∧
    readBuffer s' dstPtr 32 = d ∧
    (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) → s'.getMem addr = state.getMem addr) ∧
    (∀ r, r ≠ .x6 → s'.getReg r = state.getReg r) := by
  have hdst_ne6 : dst ≠ .x6 := by rcases hdst with rfl | rfl <;> decide
  have hdst_ne21 : dst ≠ .x21 := by rcases hdst with rfl | rfl <;> decide
  have hdst_pres : (copy4Block dst).all (fun i => decide (instrDestReg i ≠ some dst)) = true := by
    rcases hdst with rfl | rfl <;> decide
  have h21_pres : (copy4Block dst).all (fun i => decide (instrDestReg i ≠ some .x21)) = true := by
    rcases hdst with rfl | rfl <;> decide
  have hval : ∀ (i : Nat) (hi : i < (copy4Block dst).length),
      memoryArgumentsValid (((copy4Block dst).take i).foldl execInstrBr state) (copy4Block dst)[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [copy4Block, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨h21_pres, ?_⟩
         simp only [hx21, c_se12_0, c_se12_8, c_se12_16, c_se12_24, bv64_add_zero, c_ofNat_add]
         exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
      | (refine ⟨hdst_pres, ?_⟩
         simp only [hxdst, c_se12_0, c_se12_8, c_se12_16, c_se12_24, bv64_add_zero, c_ofNat_add]
         exact accessValid_8_of_aligned _ (by omega) (by omega))
  let b0 : List Instr := [.LD .x6 .x21 0#12, .SD dst .x6 0#12]
  let b1 : List Instr := [.LD .x6 .x21 8#12, .SD dst .x6 8#12]
  let b2 : List Instr := [.LD .x6 .x21 16#12, .SD dst .x6 16#12]
  let b3 : List Instr := [.LD .x6 .x21 24#12, .SD dst .x6 24#12]
  have hsp : copy4Block dst = b0 ++ b1 ++ b2 ++ b3 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  have heq : (copy4Block dst).foldl execInstrBr state = s3 := by
    simp only [hsp, List.foldl_append, s0, s1, s2, s3]
  have hp21_0 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b0 state .x21 (by rcases hdst with rfl | rfl <;> decide)).trans hx21
  have hp21_1 : s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by rcases hdst with rfl | rfl <;> decide)).trans hp21_0
  have hp21_2 : s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by rcases hdst with rfl | rfl <;> decide)).trans hp21_1
  have hpd_0 : s0.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b0 state dst (by rcases hdst with rfl | rfl <;> decide)).trans hxdst
  have hpd_1 : s1.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b1 s0 dst (by rcases hdst with rfl | rfl <;> decide)).trans hpd_0
  have hpd_2 : s2.getReg dst = BitVec.ofNat 64 dstPtr :=
    (foldl_execInstrBr_getReg_preserved b2 s1 dst (by rcases hdst with rfl | rfl <;> decide)).trans hpd_1
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 0) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [0] b0 state a
      (by rcases hdst with rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hxdst, c_ofNat_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 8) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [8] b1 s0 a
      (by rcases hdst with rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_0, c_ofNat_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 16) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [16] b2 s1 a
      (by rcases hdst with rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_1, c_ofNat_add]; exact h)
  have hm3 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 24) → s3.getMem a = s2.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd dst [24] b3 s2 a
      (by rcases hdst with rfl | rfl <;> decide)
      (by intro o ho; simp at ho; subst ho; rw [hpd_2, c_ofNat_add]; exact h)
  have hne_dst : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b →
      BitVec.ofNat 64 (dstPtr + 8 * a) ≠ BitVec.ofNat 64 (dstPtr + 8 * b) := fun a b ha hb hne =>
    bv64_ne_of_lt (by unfold MEMORY_BYTES at hrg; omega) (by unfold MEMORY_BYTES at hrg; omega) (by omega)
  have hw0 : s0.getMem (BitVec.ofNat 64 dstPtr) = wordOf256 d 0 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hx21, hxdst, c_se12_0, bv64_add_zero, MachineState.getMem_setMem_eq]
    simpa only [Nat.mul_zero, Nat.add_zero] using hsrc 0 (by decide)
  have hw1 : s1.getMem (BitVec.ofNat 64 (dstPtr + 8)) = wordOf256 d 1 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_0, hpd_0, c_se12_8, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm0 _ (Ne.symm (hdisj 0 (by decide) 1 (by decide)))]
    exact hsrc 1 (by decide)
  have hw2 : s2.getMem (BitVec.ofNat 64 (dstPtr + 16)) = wordOf256 d 2 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_1, hpd_1, c_se12_16, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (Ne.symm (hdisj 1 (by decide) 2 (by decide))),
        hm0 _ (Ne.symm (hdisj 0 (by decide) 2 (by decide)))]
    exact hsrc 2 (by decide)
  have hw3 : s3.getMem (BitVec.ofNat 64 (dstPtr + 24)) = wordOf256 d 3 := by
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, hdst_ne6, ↓reduceIte,
      hp21_2, hpd_2, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm2 _ (Ne.symm (hdisj 2 (by decide) 3 (by decide))),
        hm1 _ (Ne.symm (hdisj 1 (by decide) 3 (by decide))),
        hm0 _ (Ne.symm (hdisj 0 (by decide) 3 (by decide)))]
    exact hsrc 3 (by decide)
  have hrb : readBuffer s3 dstPtr 32 = d := by
    rw [readBuffer_32_eq_ofWords4 s3 dstPtr hal]
    have h0' : s3.getMem (BitVec.ofNat 64 dstPtr) = wordOf256 d 0 := by
      have h03 := hne_dst 0 3 (by decide) (by decide) (by decide)
      have h02 := hne_dst 0 2 (by decide) (by decide) (by decide)
      have h01 := hne_dst 0 1 (by decide) (by decide) (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at h03 h02 h01
      rw [hm3 _ h03, hm2 _ h02, hm1 _ h01, hw0]
    have h1' : s3.getMem (BitVec.ofNat 64 (dstPtr + 8)) = wordOf256 d 1 := by
      rw [hm3 _ (hne_dst 1 3 (by decide) (by decide) (by decide)),
          hm2 _ (hne_dst 1 2 (by decide) (by decide) (by decide)), hw1]
    have h2' : s3.getMem (BitVec.ofNat 64 (dstPtr + 16)) = wordOf256 d 2 := by
      rw [hm3 _ (hne_dst 2 3 (by decide) (by decide) (by decide)), hw2]
    rw [h0', h1', h2', hw3]
    exact ofWords4_wordOf256 d
  have hmem_out : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) →
      s3.getMem addr = state.getMem addr := fun addr hout => by
    rw [hm3 addr (hout 3 (by decide)), hm2 addr (hout 2 (by decide)),
        hm1 addr (hout 1 (by decide)), hm0 addr (hout 0 (by decide))]
  have hreg_out : ∀ r, r ≠ .x6 → ((copy4Block dst).foldl execInstrBr state).getReg r = state.getReg r :=
    fun r hr => foldl_execInstrBr_getReg_preserved (copy4Block dst) state r
      (reg_not_in_block (copy4Block dst) [.x6] (by rcases hdst with rfl | rfl <;> decide) r (by simpa using hr))
  exact ⟨hval, heq ▸ hrb, fun a ha => heq ▸ hmem_out a ha, hreg_out⟩

/-! ### Code Blocks of `commit` (`0..116`) Matched Against `CommitGolf.Artifact.commitCode` -/

private def commitPrologueBlock : List Instr :=
  [.ADDI .x8 .x10 0#12,   .ADDI .x26 .x11 0#12,  .ADDI .x9 .x12 0#12,
   .ADDI .x19 .x0 4#12,   .SLLI .x19 .x19 11#6,  .SLLI .x19 .x19 11#6,
   .ADDI .x6 .x0 256#12,  .SLLI .x6 .x6 11#6,    .SLLI .x6 .x6 11#6,    .ADD .x18 .x9 .x6,
   .ADDI .x6 .x0 128#12,  .SLLI .x6 .x6 11#6,    .SLLI .x6 .x6 11#6,    .ADD .x23 .x9 .x6,
   .ADDI .x21 .x0 2#12,   .SLLI .x21 .x21 11#6,  .SLLI .x21 .x21 11#6,  .SLLI .x21 .x21 11#6,
   .ADDI .x22 .x0 17#12,
   .ADDI .x5 .x0 2#12,    .ADDI .x10 .x18 0#12,
   .ADDI .x11 .x0 64#12,  .SLLI .x11 .x11 11#6,  .SLLI .x11 .x11 11#6]

/-- x17 is preserved by LeafHashPost and carries the next index directly. -/
private def commitLeafInitBlock : List Instr :=
  [.ADDI .x20 .x0 0xfff#12, .SRLI .x20 .x20 11#6, .ADDI .x17 .x0 0#12]

private def commitLeafPreBlock : List Instr :=
  [.LD .x15 .x18 0#12, .LD .x16 .x18 8#12, .AND .x16 .x16 .x20]

private def commitLeafAdvBlock : List Instr :=
  [.ADDI .x8 .x8 256#12, .ADDI .x18 .x18 16#12, .ADDI .x23 .x23 32#12, .ADDI .x17 .x17 1#12]

private def commitLowInitBlock : List Instr :=
  [.ADDI .x24 .x0 1#12, .ADDI .x25 .x0 17#12, .SRLI .x19 .x19 1#6]

private def commitLevelStartBlock : List Instr :=
  [.ADDI .x20 .x19 0#12, .SLLI .x27 .x19 1#6]

private def commitLowPrePairBlock : List Instr :=
  [.SLLI .x6 .x20 6#6, .ADD .x15 .x9 .x6, .ADDI .x16 .x15 32#12, .ADDI .x14 .x24 15#12]

private def commitLowPreHardBlock : List Instr :=
  [.SLLI .x14 .x24 2#6, .ADDI .x14 .x14 32#12]

private def commitNodeDstBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x23 .x9 .x6]

private def commitLevelNextBlock : List Instr :=
  [.ADDI .x24 .x24 1#12, .SRLI .x19 .x19 1#6]

private def commitCapPrePairBlock : List Instr :=
  [.SLLI .x6 .x20 6#6, .ADD .x15 .x9 .x6, .ADDI .x16 .x15 32#12, .ADDI .x14 .x24 95#12]

private def commitCapMaskBlock : List Instr :=
  [.LD .x6 .x21 24#12, .SLLI .x6 .x6 8#6, .SRLI .x6 .x6 8#6, .SD .x21 .x6 24#12]

private def commitRootPreBlock : List Instr :=
  [.ADDI .x15 .x9 64#12, .ADDI .x16 .x9 96#12, .ADDI .x14 .x0 119#12]

private def commitHaltSetupBlock : List Instr :=
  [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

private theorem commit_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 314)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.commitCode base blk :=
  ⟨h, hall⟩

section CommitDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

private theorem bm_prologue : BlockMatches CommitGolf.Artifact.commitCode 0 commitPrologueBlock :=
  commit_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_rand_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨24, by decide⟩) = some (.base .ECALL) := rfl
private theorem bm_leaf_init : BlockMatches CommitGolf.Artifact.commitCode 25 commitLeafInitBlock :=
  commit_block_matches 25 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_leaf_pre : BlockMatches CommitGolf.Artifact.commitCode 28 commitLeafPreBlock :=
  commit_block_matches 28 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_leaf_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨31, by decide⟩) = some (.base (.JAL .x1 344#21)) := rfl
private theorem bm_leaf_copy : BlockMatches CommitGolf.Artifact.commitCode 32 (copy4Block .x23) :=
  commit_block_matches 32 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_leaf_adv : BlockMatches CommitGolf.Artifact.commitCode 40 commitLeafAdvBlock :=
  commit_block_matches 40 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_leaf_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨44, by decide⟩) = some (.base (.BLTU .x17 .x19 0x1fc0#13)) := rfl
private theorem bm_low_init : BlockMatches CommitGolf.Artifact.commitCode 45 commitLowInitBlock :=
  commit_block_matches 45 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_low_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨48, by decide⟩) = some (.base (.BGEU .x24 .x25 0x68#13)) := rfl
private theorem bm_low_start : BlockMatches CommitGolf.Artifact.commitCode 49 commitLevelStartBlock :=
  commit_block_matches 49 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_low_prepair : BlockMatches CommitGolf.Artifact.commitCode 51 commitLowPrePairBlock :=
  commit_block_matches 51 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_low_jal_pair : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨55, by decide⟩) = some (.base (.JAL .x1 0x378#21)) := rfl
private theorem bm_low_prehard : BlockMatches CommitGolf.Artifact.commitCode 56 commitLowPreHardBlock :=
  commit_block_matches 56 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_low_jal_hard : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨58, by decide⟩) = some (.base (.JAL .x1 0x300#21)) := rfl
private theorem bm_low_dst : BlockMatches CommitGolf.Artifact.commitCode 59 commitNodeDstBlock :=
  commit_block_matches 59 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_low_copy : BlockMatches CommitGolf.Artifact.commitCode 61 (copy4Block .x23) :=
  commit_block_matches 61 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_low_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨69, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem dm_low_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨70, by decide⟩) = some (.base (.BLTU .x20 .x27 0x1fb4#13)) := rfl
private theorem bm_low_next : BlockMatches CommitGolf.Artifact.commitCode 71 commitLevelNextBlock :=
  commit_block_matches 71 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_low_jal_loop : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨73, by decide⟩) = some (.base (.JAL .x0 0x1fff9c#21)) := rfl
private theorem dm_cap_init : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨74, by decide⟩) = some (.base (.ADDI .x25 .x0 24#12)) := rfl
private theorem dm_cap_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨75, by decide⟩) = some (.base (.BGEU .x24 .x25 0x6c#13)) := rfl
private theorem bm_cap_start : BlockMatches CommitGolf.Artifact.commitCode 76 commitLevelStartBlock :=
  commit_block_matches 76 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_cap_prepair : BlockMatches CommitGolf.Artifact.commitCode 78 commitCapPrePairBlock :=
  commit_block_matches 78 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_cap_jal_pair : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨82, by decide⟩) = some (.base (.JAL .x1 0x30c#21)) := rfl
private theorem bm_cap_mask : BlockMatches CommitGolf.Artifact.commitCode 83 commitCapMaskBlock :=
  commit_block_matches 83 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_cap_dst : BlockMatches CommitGolf.Artifact.commitCode 87 commitNodeDstBlock :=
  commit_block_matches 87 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_cap_copy : BlockMatches CommitGolf.Artifact.commitCode 89 (copy4Block .x23) :=
  commit_block_matches 89 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_cap_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨97, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem dm_cap_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨98, by decide⟩) = some (.base (.BLTU .x20 .x27 0x1fb0#13)) := rfl
private theorem bm_cap_next : BlockMatches CommitGolf.Artifact.commitCode 99 commitLevelNextBlock :=
  commit_block_matches 99 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_cap_jal_loop : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨101, by decide⟩) = some (.base (.JAL .x0 0x1fff98#21)) := rfl
private theorem bm_root_pre : BlockMatches CommitGolf.Artifact.commitCode 102 commitRootPreBlock :=
  commit_block_matches 102 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_root_jal_pair : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨105, by decide⟩) = some (.base (.JAL .x1 0x2b0#21)) := rfl
private theorem bm_root_copy : BlockMatches CommitGolf.Artifact.commitCode 106 (copy4Block .x26) :=
  commit_block_matches 106 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem bm_halt_setup : BlockMatches CommitGolf.Artifact.commitCode 114 commitHaltSetupBlock :=
  commit_block_matches 114 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem dm_halt_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨116, by decide⟩) = some (.base .ECALL) := rfl

end CommitDecode

attribute [local irreducible] CommitGolf.Artifact.commitCode CommitGolf.Artifact.commitData

/-! ### Phase 4: Root (`h = 24`, `102..116`, `52` steps, `59` cy, `1` call) -/

private theorem commit_phase4 (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 102))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hheap : ∀ h < DEPTH, ∀ u < 2 ^ (DEPTH - h),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (52 + fuel) state (fun exec calls =>
      exec.exit = .success ∧ exec.cycles = 59 ∧ exec.oracleCalls = 1 ∧ calls = 1 ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  let leafFn := honestLeafFn oracle.compression message salts
  let sPre := commitRootPreBlock.foldl execInstrBr state
  let sJal := execInstrBr sPre (.JAL .x1 0x2b0#21)
  have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 105) := by
    rw [pc_foldl_linear commitRootPreBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitRootPreBlock state a (by decide) (by simp)
  have hPre_regs : sPre.getReg .x15 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 64) ∧
      sPre.getReg .x16 = BitVec.ofNat 64 (COMMIT_TRAP_BASE + 96) ∧
      sPre.getReg .x14 = BitVec.ofNat 64 119 ∧
      sPre.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      sPre.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE := by
    refine ⟨?_, ?_, ?_,
      (foldl_execInstrBr_getReg_preserved commitRootPreBlock state .x21 (by decide)).trans hx21,
      (foldl_execInstrBr_getReg_preserved commitRootPreBlock state .x26 (by decide)).trans hx26⟩
    · simp only [sPre, commitRootPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9, c_se12_64, c_ofNat_add]
    · simp only [sPre, commitRootPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx9, c_se12_96, c_ofNat_add]
    · simp only [sPre, commitRootPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        c_se12_119, BitVec.zero_add]
  have hJal_pc : sJal.pc = BitVec.ofNat 64 (0x1000 + 4 * (117 + 160)) := by
    simp only [sJal, execInstrBr, setPC_pc, hPre_pc]
    rw [show signExtend21 0x2b0#21 = BitVec.ofNat 64 688 by decide, c_ofNat_add]
  have hJal_x1 : sJal.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 106) := by
    simp only [sJal, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hPre_pc, pc_add_4]
  have hJal_mem : ∀ a, sJal.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPre _ a rfl).trans (hPre_mem a)
  have hJal_L : readBuffer sJal (COMMIT_TRAP_BASE + 64) 32 = treeNode oracle.compression leafFn 23 0 := by
    have h1 := hheap 23 (by decide) 0 (by decide)
    have h2 : COMMIT_TRAP_BASE + 32 * heapSlot 23 0 = COMMIT_TRAP_BASE + 64 := by
      unfold heapSlot DEPTH LOG_LENGTH; decide
    rw [h2] at h1
    exact (readBuffer_32_congr sJal state _ (by unfold COMMIT_TRAP_BASE; omega)
      (fun j _ => hJal_mem _)).trans h1
  have hJal_R : readBuffer sJal (COMMIT_TRAP_BASE + 96) 32 = treeNode oracle.compression leafFn 23 1 := by
    have h1 := hheap 23 (by decide) 1 (by decide)
    have h2 : COMMIT_TRAP_BASE + 32 * heapSlot 23 1 = COMMIT_TRAP_BASE + 96 := by
      unfold heapSlot DEPTH LOG_LENGTH; decide
    rw [h2] at h1
    exact (readBuffer_32_congr sJal state _ (by unfold COMMIT_TRAP_BASE; omega)
      (fun j _ => hJal_mem _)).trans h1
  have hL_clean : (readBuffer sJal (COMMIT_TRAP_BASE + 64) 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal_L]
    exact treeNode_clean248 oracle.compression leafFn (honestLeafFn_clean248 oracle.compression message salts) 23 (by decide) 0
  have hR_clean : (readBuffer sJal (COMMIT_TRAP_BASE + 96) 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal_R]
    exact treeNode_clean248 oracle.compression leafFn (honestLeafFn_clean248 oracle.compression message salts) 23 (by decide) 1
  have hRootEq : oracle.compression (packPair31 (readBuffer sJal (COMMIT_TRAP_BASE + 64) 32)
      (readBuffer sJal (COMMIT_TRAP_BASE + 96) 32) (BitVec.ofNat 8 119)) =
      specRoot oracle.compression message salts := by
    rw [hJal_L, hJal_R]
    conv_rhs => unfold specRoot; rw [show DEPTH = 23 + 1 by rfl, treeNode]
    unfold parentDigest
    simp only [show ¬ (23 + 1 < CAP_START) by decide, show ¬ (23 + 1 < DEPTH) by decide, ↓reduceIte]
    rfl
  rw [show 52 + fuel = commitRootPreBlock.length + ((37 + (11 + fuel)) + 1) by
    change 52 + fuel = 3 + ((37 + (11 + fuel)) + 1); omega]
  apply commitReach_linear commitRootPreBlock bm_root_pre (by decide) (by decide) state hpc
    (fun i hi => by simp only [commitRootPreBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply commitReach_single (.JAL .x1 0x2b0#21) (by decide) dm_root_jal_pair (by simp) sPre hPre_pc rfl
  obtain ⟨sR, hR_post, hR_run⟩ := sub_pack_pair31_oracle CommitGolf.Artifact.commitCode
    (decode 8 CommitGolf.Artifact.commitData) 117 commit_has_core_subroutines (by decide) sJal hJal_pc
    ((getReg_execInstrBr_of_ne sPre _ .x21 (by decide)).trans hPre_regs.2.2.2.1)
    (COMMIT_TRAP_BASE + 64) (COMMIT_TRAP_BASE + 96) 119
    (by unfold COMMIT_TRAP_BASE; omega) (by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega)
    (by unfold COMMIT_TRAP_BASE; omega) (by unfold COMMIT_TRAP_BASE MEMORY_BYTES; omega)
    (fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega))
    (fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold COMMIT_TRAP_BASE SCRATCH_IO; omega))
    ((getReg_execInstrBr_of_ne sPre _ .x15 (by decide)).trans hPre_regs.1)
    ((getReg_execInstrBr_of_ne sPre _ .x16 (by decide)).trans hPre_regs.2.1)
    ((getReg_execInstrBr_of_ne sPre _ .x14 (by decide)).trans hPre_regs.2.2.1) (by decide)
    hL_clean hR_clean (hio_hi.of_mem_outside8 (fun a _ => hJal_mem a)) oracle
  apply commitReach_of_oracle_step (hR_run (11 + fuel) true)
  have hR_pc : sR.pc = BitVec.ofNat 64 (0x1000 + 4 * 106) := by
    rw [hR_post.2.1, hJal_x1, c_mask4 _ (by decide) (by decide)]
  have hR_out : ∀ j < 4, sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) =
      wordOf256 (specRoot oracle.compression message salts) j := by
    intro j hj; rw [hR_post.2.2.1 j hj, hRootEq]
  have hR_mem : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sR.getMem addr = state.getMem addr := fun addr h =>
    (hR_post.2.2.2.1 addr h).trans (hJal_mem addr)
  have hR_21 : sR.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (hR_post.2.2.2.2 .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sPre _ .x21 (by decide)).trans hPre_regs.2.2.2.1)
  have hR_26 : sR.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE :=
    (hR_post.2.2.2.2 .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sPre _ .x26 (by decide)).trans hPre_regs.2.2.2.2)
  have hcp := copy4Block_spec .x26 (Or.inr rfl) sR COMMIT_ROOT_BASE (specRoot oracle.compression message salts)
    hR_21 hR_26 (by unfold COMMIT_ROOT_BASE; omega) (by unfold COMMIT_ROOT_BASE MEMORY_BYTES; omega)
    (fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_ROOT_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold COMMIT_ROOT_BASE SCRATCH_IO; omega))
    hR_out
  let sCp := (copy4Block .x26).foldl execInstrBr sR
  let sHs := commitHaltSetupBlock.foldl execInstrBr sCp
  rw [show 11 + fuel = (copy4Block .x26).length + (commitHaltSetupBlock.length + (fuel + 1)) by
    change 11 + fuel = 8 + (2 + (fuel + 1)); omega]
  apply commitReach_linear (copy4Block .x26) bm_root_copy (by decide) (by decide) sR hR_pc hcp.1
  have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 114) := by
    rw [pc_foldl_linear (copy4Block .x26) sR (by decide), hR_pc, ← BitVec.ofNat_add]; rfl
  apply commitReach_linear commitHaltSetupBlock bm_halt_setup (by decide) (by decide) sCp hCp_pc
    (fun i hi => by simp only [commitHaltSetupBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hHs_pc : sHs.pc = BitVec.ofNat 64 (0x1000 + 4 * 116) := by
    rw [pc_foldl_linear commitHaltSetupBlock sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
  have hHs_x5 : sHs.getReg .x5 = 1 := by
    simp only [sHs, commitHaltSetupBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, c_se12_1, BitVec.zero_add]; rfl
  have hHs_x10 : sHs.getReg .x10 = 0 := by
    simp only [sHs, commitHaltSetupBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, c_se12_0, BitVec.zero_add]
  have hHs_mem : ∀ a, sHs.getMem a = sCp.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitHaltSetupBlock sCp a (by decide) (by simp)
  have hfetch : fetch (submission.image .commit) sHs = some (.base .ECALL) :=
    commit_fetch sHs 116 (.base .ECALL) (by decide) hHs_pc (by rw [packed_get_eq_getDiv]; exact dm_halt_ecall)
  refine ⟨⟨.success, sHs, 1, 0⟩, 0, ?_, ?_⟩
  · rw [execute_halt_ecall _ sHs fuel true hfetch hHs_x5, oracle_run_pure]
    simp only [hHs_x10, ↓reduceIte]
  · have hcy0 : blockCycles commitRootPreBlock = 3 := rfl
    have hcy1 : blockCycles (copy4Block .x26) = 8 := rfl
    have hcy2 : blockCycles commitHaltSetupBlock = 2 := rfl
    simp only [charge_charge, hcy0, hcy1, hcy2, instructionCycles]
    dsimp only [Execution.charge]
    refine ⟨rfl, rfl, rfl, trivial, ?_, ?_, ?_⟩
    · exact (readBuffer_32_congr sHs sCp COMMIT_ROOT_BASE (by unfold COMMIT_ROOT_BASE; omega)
        (fun j _ => hHs_mem _)).trans hcp.2.1
    · intro h hh u hu
      have hslot := heapSlot_lt_2len hh hu
      have hne_root : ∀ j < 4, ∀ k < 4,
          BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot h u + 8 * j) ≠ BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * k) :=
        fun j hj k hk => bv64_ne_of_lt (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (by unfold COMMIT_ROOT_BASE; omega) (by unfold COMMIT_TRAP_BASE COMMIT_ROOT_BASE; omega)
      exact (readBuffer_32_congr sHs state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (fun j hj => (hHs_mem _).trans ((hcp.2.2.1 _ (hne_root j hj)).trans
          (hR_mem _ (fun k hk => heap_word_ne_io hslot hj hk))))).trans (hheap h hh u hu)
    · intro i b hb
      have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
        have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
      have hdw_eq : 8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8) =
          COMMIT_SALT_BASE + 16 * i.val + 8 * (b / 8) := by
        unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; have := len_eq; omega
      have hne_root : ∀ k < 4, BitVec.ofNat 64 (8 * ((COMMIT_SALT_BASE + 16 * i.val + b) / 8)) ≠
          BitVec.ofNat 64 (COMMIT_ROOT_BASE + 8 * k) := fun k hk =>
        bv64_ne_of_lt (by omega) (by unfold COMMIT_ROOT_BASE; omega)
          (by rw [hdw_eq]; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_ROOT_BASE; have := len_eq; omega)
      exact (maskSaltByte_eq_of_getMem_eq sHs state b _ ha_lt
        ((hHs_mem _).trans ((hcp.2.2.1 _ hne_root).trans
          (hR_mem _ (fun k hk => salt_dw_ne_io hb hk))))).trans (hsalts i b hb)

/-! ### Phase 3: Cap Levels (`h = 17..23`, `74..101`, `14,776` steps, `16,554` cy, `254` calls) -/

private theorem commit_cap_mask_spec (state : MachineState) (d : Digest)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hsrc : ∀ j < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) :
    let s' := commitCapMaskBlock.foldl execInstrBr state
    (∀ (i : Nat) (hi : i < commitCapMaskBlock.length),
      memoryArgumentsValid ((commitCapMaskBlock.take i).foldl execInstrBr state) commitCapMaskBlock[i] = true) ∧
    (∀ j < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 (mask248 d) j) ∧
    (∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) → s'.getMem addr = state.getMem addr) ∧
    (∀ r, r ≠ .x6 → s'.getReg r = state.getReg r) := by
  have h21_pres : commitCapMaskBlock.all (fun i => decide (instrDestReg i ≠ some .x21)) = true := by decide
  have hval : ∀ (i : Nat) (hi : i < commitCapMaskBlock.length),
      memoryArgumentsValid ((commitCapMaskBlock.take i).foldl execInstrBr state) commitCapMaskBlock[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [commitCapMaskBlock, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl
    · refine ⟨h21_pres, ?_⟩
      simp only [hx21, c_se12_24, c_ofNat_add]
      exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
    · exact fun _ => rfl
    · exact fun _ => rfl
    · refine ⟨h21_pres, ?_⟩
      simp only [hx21, c_se12_24, c_ofNat_add]
      exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  have hmem_out : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) →
      (commitCapMaskBlock.foldl execInstrBr state).getMem addr = state.getMem addr := fun addr hne =>
    foldl_execInstrBr_getMem_outside_sd .x21 [24] commitCapMaskBlock state addr (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hx21, c_ofNat_add]; exact hne)
  have hreg_out : ∀ r, r ≠ .x6 → (commitCapMaskBlock.foldl execInstrBr state).getReg r = state.getReg r :=
    fun r hr => foldl_execInstrBr_getReg_preserved commitCapMaskBlock state r
      (reg_not_in_block commitCapMaskBlock [.x6] (by decide) r (by simpa using hr))
  have hw3 : (commitCapMaskBlock.foldl execInstrBr state).getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) =
      ((wordOf256 d 3) <<< 8) >>> 8 := by
    simp only [commitCapMaskBlock, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx21, c_se12_24, c_ofNat_add, MachineState.getMem_setMem_eq]
    have h3 := hsrc 3 (by decide)
    rw [show SCRATCH_IO + 24 = SCRATCH_IO + 8 * 3 by omega, h3]; rfl
  refine ⟨hval, fun j hj => ?_, hmem_out, hreg_out⟩
  rw [wordOf256_mask248 d j hj]
  by_cases hj3 : j = 3
  · subst hj3; simp only [↓reduceIte]; exact hw3
  · simp only [hj3, ↓reduceIte]
    rw [hmem_out _ (bv64_ne_of_lt (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega))]
    exact hsrc j hj

private theorem commit_cap_inner_step (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh_lo : CAP_START ≤ h) (hh_hi : h < DEPTH)
    (u : Nat) (hu : u < 2 ^ (DEPTH - h))
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 78))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (heapSlot h u))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 DEPTH)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)))
    (hheap_prev : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hheap_cur : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state)
    {Q : Execution → Nat → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < 2 ^ (DEPTH - h) then 78 else 99)) →
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x20 = BitVec.ofNat 64 (heapSlot h (u + 1)) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x24 = BitVec.ofNat 64 h →
      s'.getReg .x25 = BitVec.ofNat 64 DEPTH →
      s'.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE →
      s'.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) →
      (∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) →
      (∀ v < u + 1,
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v) →
      (∀ i : Index, ∀ b < 15,
        maskSaltByte b (s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
          ((0#3) ++ salts i).extractLsb' (8 * b) 8) →
      ZeroIOHi s' →
      CommitReach oracle fuel s' (fun e c => Q (e.charge 65 1) (1 + c))) :
    CommitReach oracle (58 + fuel) state Q := by
  let leafFn := honestLeafFn oracle.compression message salts
  have hslot_lt : heapSlot h u < 2 * LENGTH := heapSlot_lt_2len hh_hi hu
  have hchild_exp : 2 ^ (DEPTH - (h - 1)) = 2 * 2 ^ (DEPTH - h) := by
    have heq : DEPTH - (h - 1) = (DEPTH - h) + 1 := by unfold CAP_START DEPTH at *; omega
    rw [heq, Nat.pow_succ]; omega
  have hslotL : 2 * heapSlot h u = heapSlot (h - 1) (2 * u) := by
    unfold heapSlot; rw [hchild_exp]; omega
  have hslotR : 2 * heapSlot h u + 1 = heapSlot (h - 1) (2 * u + 1) := by
    unfold heapSlot; rw [hchild_exp]; omega
  have hslotL_lt : heapSlot (h - 1) (2 * u) < 2 * LENGTH :=
    heapSlot_lt_2len (by omega) (by rw [hchild_exp]; omega)
  have hslotR_lt : heapSlot (h - 1) (2 * u + 1) < 2 * LENGTH :=
    heapSlot_lt_2len (by omega) (by rw [hchild_exp]; omega)
  let Lptr := COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * u)
  let Rptr := COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * u + 1)
  let dstPtr := COMMIT_TRAP_BASE + 32 * heapSlot h u
  let sPre := commitCapPrePairBlock.foldl execInstrBr state
  let sJal := execInstrBr sPre (.JAL .x1 0x30c#21)
  have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 82) := by
    rw [pc_foldl_linear commitCapPrePairBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitCapPrePairBlock state a (by decide) (by simp)
  have hPre_reg : ∀ r, r ∉ [.x6, .x14, .x15, .x16] → sPre.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitCapPrePairBlock state r
      (reg_not_in_block commitCapPrePairBlock [.x6, .x14, .x15, .x16] (by decide) r hr)
  have hPre_args : sPre.getReg .x15 = BitVec.ofNat 64 Lptr ∧
      sPre.getReg .x16 = BitVec.ofNat 64 Rptr ∧
      sPre.getReg .x14 = BitVec.ofNat 64 (h + 95) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [sPre, commitCapPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx9, sh6_toNat, c_ofNat_shl, c_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [Lptr, ← hslotL]; omega)
    · simp only [sPre, commitCapPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx9, c_se12_32, sh6_toNat, c_ofNat_shl, c_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [Rptr, ← hslotR]; omega)
    · simp only [sPre, commitCapPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx24, c_se12_95, c_ofNat_add]
  have hJal_pc : sJal.pc = BitVec.ofNat 64 (0x1000 + 4 * (117 + 160)) := by
    simp only [sJal, execInstrBr, setPC_pc, hPre_pc]
    rw [show signExtend21 0x30c#21 = BitVec.ofNat 64 780 by decide, c_ofNat_add]
  have hJal_x1 : sJal.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 83) := by
    simp only [sJal, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hPre_pc, pc_add_4]
  have hJal_mem : ∀ a, sJal.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPre _ a rfl).trans (hPre_mem a)
  have hJal_L : readBuffer sJal Lptr 32 = treeNode oracle.compression leafFn (h - 1) (2 * u) :=
    (readBuffer_32_congr sJal state Lptr (by unfold Lptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (fun _ _ => hJal_mem _)).trans (hheap_prev (h - 1) (by unfold CAP_START at *; omega) (2 * u) (by rw [hchild_exp]; omega))
  have hJal_R : readBuffer sJal Rptr 32 = treeNode oracle.compression leafFn (h - 1) (2 * u + 1) :=
    (readBuffer_32_congr sJal state Rptr (by unfold Rptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (fun _ _ => hJal_mem _)).trans (hheap_prev (h - 1) (by unfold CAP_START at *; omega) (2 * u + 1) (by rw [hchild_exp]; omega))
  have hL_clean : (readBuffer sJal Lptr 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal_L]; exact treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) (2 * u)
  have hR_clean : (readBuffer sJal Rptr 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal_R]; exact treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) (2 * u + 1)
  rw [show 58 + fuel = commitCapPrePairBlock.length + ((37 + (4 + (2 + (8 + ((fuel + 1) + 1))))) + 1) by
    change 58 + fuel = 4 + ((37 + (4 + (2 + (8 + ((fuel + 1) + 1))))) + 1); omega]
  apply commitReach_linear commitCapPrePairBlock bm_cap_prepair (by decide) (by decide) state hpc
    (fun i hi => by simp only [commitCapPrePairBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply commitReach_single (.JAL .x1 0x30c#21) (by decide) dm_cap_jal_pair (by simp) sPre hPre_pc rfl
  obtain ⟨sR, hR_post, hR_run⟩ := sub_pack_pair31_oracle CommitGolf.Artifact.commitCode
    (decode 8 CommitGolf.Artifact.commitData) 117 commit_has_core_subroutines (by decide) sJal hJal_pc
    ((getReg_execInstrBr_of_ne sPre _ .x21 (by decide)).trans ((hPre_reg .x21 (by decide)).trans hx21))
    Lptr Rptr (h + 95)
    (by unfold Lptr COMMIT_TRAP_BASE; omega) (by unfold Lptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (by unfold Rptr COMMIT_TRAP_BASE; omega) (by unfold Rptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (fun j hj k hk => heap_word_ne_io hslotL_lt hj hk)
    (fun j hj k hk => heap_word_ne_io hslotR_lt hj hk)
    ((getReg_execInstrBr_of_ne sPre _ .x15 (by decide)).trans hPre_args.1)
    ((getReg_execInstrBr_of_ne sPre _ .x16 (by decide)).trans hPre_args.2.1)
    ((getReg_execInstrBr_of_ne sPre _ .x14 (by decide)).trans hPre_args.2.2) (by rw [depth_eq] at hh_hi; omega)
    hL_clean hR_clean (hio_hi.of_mem_outside8 (fun a _ => hJal_mem a)) oracle
  apply commitReach_of_oracle_step (hR_run _ true)
  let dRaw := oracle.compression (packPair31 (readBuffer sJal Lptr 32) (readBuffer sJal Rptr 32) (BitVec.ofNat 8 (h + 95)))
  have hNodeEq : mask248 dRaw = treeNode oracle.compression leafFn h u := by
    have hh1 : h = (h - 1) + 1 := by unfold CAP_START at *; omega
    conv_rhs => rw [hh1, treeNode, ← hh1]
    unfold parentDigest
    simp only [show ¬ (h < CAP_START) by omega, hh_hi, ↓reduceIte, dRaw, hJal_L, hJal_R]
    rw [show 0x70 + (h - CAP_START) = h + 95 by have := cap_eq; omega]
  have hR_pc : sR.pc = BitVec.ofNat 64 (0x1000 + 4 * 83) := by
    rw [hR_post.2.1, hJal_x1, c_mask4 _ (by decide) (by decide)]
  have hR_reg : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] →
      sR.getReg r = state.getReg r := fun r hr =>
    (hR_post.2.2.2.2 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))).trans
      ((getReg_execInstrBr_of_ne sPre _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; apply hr; subst hm; simp)).trans
        (hPre_reg r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))))
  have hmask := commit_cap_mask_spec sR dRaw ((hR_reg .x21 (by decide)).trans hx21) hR_post.2.2.1
  let sMk := commitCapMaskBlock.foldl execInstrBr sR
  let sDst := commitNodeDstBlock.foldl execInstrBr sMk
  apply commitReach_linear commitCapMaskBlock bm_cap_mask (by decide) (by decide) sR hR_pc hmask.1
  have hMk_pc : sMk.pc = BitVec.ofNat 64 (0x1000 + 4 * 87) := by
    rw [pc_foldl_linear commitCapMaskBlock sR (by decide), hR_pc, ← BitVec.ofNat_add]; rfl
  have hMk_reg : ∀ r, r ≠ .x6 → sMk.getReg r = sR.getReg r := hmask.2.2.2
  apply commitReach_linear commitNodeDstBlock bm_cap_dst (by decide) (by decide) sMk hMk_pc
    (fun i hi => by simp only [commitNodeDstBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hDst_pc : sDst.pc = BitVec.ofNat 64 (0x1000 + 4 * 89) := by
    rw [pc_foldl_linear commitNodeDstBlock sMk (by decide), hMk_pc, ← BitVec.ofNat_add]; rfl
  have hDst_x23 : sDst.getReg .x23 = BitVec.ofNat 64 dstPtr := by
    simp only [sDst, commitNodeDstBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hMk_reg .x20 (by decide), hR_reg .x20 (by decide), hx20,
      hMk_reg .x9 (by decide), hR_reg .x9 (by decide), hx9, sh5_toNat, c_ofNat_shl, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [dstPtr]; omega)
  have hDst_mem : ∀ a, sDst.getMem a = sMk.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitNodeDstBlock sMk a (by decide) (by simp)
  have hDst_reg : ∀ r, r ∉ [.x6, .x23] → sDst.getReg r = sMk.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitNodeDstBlock sMk r
      (reg_not_in_block commitNodeDstBlock [.x6, .x23] (by decide) r hr)
  have hcp := copy4Block_spec .x23 (Or.inl rfl) sDst dstPtr (mask248 dRaw)
    ((hDst_reg .x21 (by decide)).trans ((hMk_reg .x21 (by decide)).trans ((hR_reg .x21 (by decide)).trans hx21)))
    hDst_x23 (by unfold dstPtr COMMIT_TRAP_BASE; omega)
    (by unfold dstPtr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (fun j hj k hk => heap_word_ne_io hslot_lt hj (by omega))
    (fun k hk => (hDst_mem _).trans (hmask.2.1 k hk))
  let sCp := (copy4Block .x23).foldl execInstrBr sDst
  let sInc := execInstrBr sCp (.ADDI .x20 .x20 1#12)
  let sEnd := execInstrBr sInc (.BLTU .x20 .x27 0x1fb0#13)
  apply commitReach_linear (copy4Block .x23) bm_cap_copy (by decide) (by decide) sDst hDst_pc hcp.1
  have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 97) := by
    rw [pc_foldl_linear (copy4Block .x23) sDst (by decide), hDst_pc, ← BitVec.ofNat_add]; rfl
  apply commitReach_single (.ADDI .x20 .x20 1#12) (by decide) dm_cap_inc (by simp) sCp hCp_pc rfl
  have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 98) := by
    simp only [sInc, execInstrBr, setPC_pc, hCp_pc, pc_add_4]
  apply commitReach_single (.BLTU .x20 .x27 0x1fb0#13) (by decide) dm_cap_bltu (by simp) sInc hInc_pc rfl
  have hpres_reg : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x23, .x28, .x29, .x30, .x31] →
      sEnd.getReg r = state.getReg r := fun r hr => by
    have hne20 : r ≠ .x20 := by intro h; subst h; exact hr (by decide)
    have hne6 : r ≠ .x6 := by intro h; subst h; exact hr (by decide)
    have hne623 : r ∉ [.x6, .x23] := fun hm => hr (mem_subset_of_all _ _ (by decide) hm)
    have hneR : r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] :=
      fun hm => hr (mem_subset_of_all _ _ (by decide) hm)
    exact (getReg_execInstrBr_of_ne sInc _ r (by simp [instrDestReg])).trans
      ((getReg_execInstrBr_of_ne sCp _ r (by simp [instrDestReg, hne20.symm])).trans
        ((hcp.2.2.2 r hne6).trans ((hDst_reg r hne623).trans ((hMk_reg r hne6).trans (hR_reg r hneR)))))
  have hInc_x20 : sInc.getReg .x20 = BitVec.ofNat 64 (heapSlot h (u + 1)) := by
    have hCp20 : sCp.getReg .x20 = BitVec.ofNat 64 (heapSlot h u) :=
      (hcp.2.2.2 .x20 (by decide)).trans ((hDst_reg .x20 (by decide)).trans ((hMk_reg .x20 (by decide)).trans ((hR_reg .x20 (by decide)).trans hx20)))
    simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp20, c_se12_1, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold heapSlot; omega)
  have hInc_x27 : sInc.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) :=
    (getReg_execInstrBr_of_ne sCp _ .x27 (by decide)).trans
      ((hcp.2.2.2 .x27 (by decide)).trans ((hDst_reg .x27 (by decide)).trans ((hMk_reg .x27 (by decide)).trans ((hR_reg .x27 (by decide)).trans hx27))))
  have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < 2 ^ (DEPTH - h) then 78 else 99)) := by
    have hbd1 : heapSlot h (u + 1) < 2 ^ 64 := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by have := depth_eq; omega)
      unfold heapSlot at *; omega
    have hbd2 : 2 * 2 ^ (DEPTH - h) < 2 ^ 64 := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by have := depth_eq; omega)
      omega
    simp only [sEnd, execInstrBr, hInc_x20, hInc_x27, hInc_pc]
    by_cases hlt : u + 1 < 2 ^ (DEPTH - h)
    · have hult : BitVec.ult (BitVec.ofNat 64 (heapSlot h (u + 1))) (BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h))) = true :=
        c_ult_of_lt hbd1 hbd2 (by unfold heapSlot; omega)
      simp only [hlt, hult, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x1fb0#13 = BitVec.ofNat 64 (2 ^ 64 - 80) by decide, c_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    · have hult : BitVec.ult (BitVec.ofNat 64 (heapSlot h (u + 1))) (BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h))) = false :=
        c_ult_of_ge hbd1 hbd2 (by unfold heapSlot; omega)
      simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
  have hEnd_mem : ∀ a, sEnd.getMem a = sCp.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sInc _ a rfl).trans (getMem_execInstrBr_of_no_write sCp _ a rfl)
  have hEnd_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) →
      (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sEnd.getMem a = state.getMem a := fun a hdst hio =>
    (hEnd_mem a).trans ((hcp.2.2.1 a hdst).trans ((hDst_mem a).trans
      ((hmask.2.2.1 a (hio 3 (by decide))).trans ((hR_post.2.2.2.1 a hio).trans (hJal_mem a)))))
  refine commitReach_mono (hcont sEnd hEnd_pc
    ((hpres_reg .x9 (by decide)).trans hx9)
    ((hpres_reg .x19 (by decide)).trans hx19)
    ((getReg_execInstrBr_of_ne sInc _ .x20 (by decide)).trans hInc_x20)
    ((hpres_reg .x21 (by decide)).trans hx21)
    ((hpres_reg .x24 (by decide)).trans hx24)
    ((hpres_reg .x25 (by decide)).trans hx25)
    ((hpres_reg .x26 (by decide)).trans hx26)
    ((hpres_reg .x27 (by decide)).trans hx27)
    (fun h' hh' v hv => by
      have hne := heapSlot_ne_of_lt (u1 := v) hh' (by omega) hu
      have hsl := heapSlot_lt_2len (u := v) (by omega) hv
      exact (readBuffer_32_congr sEnd state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (fun j hj => hEnd_mem_out _ (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne)
          (fun k hk => heap_word_ne_io hsl hj hk))).trans (hheap_prev h' hh' v hv))
    (fun v hv => by
      by_cases hvu : v = u
      · subst hvu
        exact (readBuffer_32_congr sEnd sCp dstPtr (by unfold dstPtr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun _ _ => hEnd_mem _)).trans (hcp.2.1.trans hNodeEq)
      · have hne := heapSlot_ne_same (h := h) hvu
        have hsl := heapSlot_lt_2len (u := v) hh_hi (by omega)
        exact (readBuffer_32_congr sEnd state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun j hj => hEnd_mem_out _ (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne)
            (fun k hk => heap_word_ne_io hsl hj hk))).trans (hheap_cur v (by omega)))
    (fun i b hb => by
      have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
        have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
      exact (maskSaltByte_eq_of_getMem_eq sEnd state b _ ha_lt
        (hEnd_mem_out _ (fun k hk => salt_dw_ne_heap_word hb hslot_lt hk)
          (fun k hk => salt_dw_ne_io hb hk))).trans (hsalts i b hb))
    (fun k hk1 hk2 => (hEnd_mem_out _ (fun j hj => io_hi_ne_heap_word hslot_lt hj hk1 hk2)
      (fun j hj => io_hi_ne_io_lo hj hk1 hk2)).trans (hio_hi k hk1 hk2))) ?_
  intro e c hq
  have hcy0 : blockCycles commitCapPrePairBlock = 4 := rfl
  have hcy1 : blockCycles commitCapMaskBlock = 4 := rfl
  have hcy2 : blockCycles commitNodeDstBlock = 2 := rfl
  have hcy3 : blockCycles (copy4Block .x23) = 8 := rfl
  simp only [charge_charge, hcy0, hcy1, hcy2, hcy3, instructionCycles] at hq ⊢
  exact hq

private theorem commit_cap_inner_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh_lo : CAP_START ≤ h) (hh_hi : h < DEPTH)
    (rem u : Nat) (hrem : 1 ≤ rem) (hsum : u + rem = 2 ^ (DEPTH - h))
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 78))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (heapSlot h u))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 DEPTH)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)))
    (hheap_prev : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hheap_cur : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state)
    {Q : Execution → Nat → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 99) →
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x24 = BitVec.ofNat 64 h →
      s'.getReg .x25 = BitVec.ofNat 64 DEPTH →
      s'.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE →
      (∀ h' ≤ h, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) →
      (∀ i : Index, ∀ b < 15,
        maskSaltByte b (s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
          ((0#3) ++ salts i).extractLsb' (8 * b) 8) →
      ZeroIOHi s' →
      CommitReach oracle fuel s' (fun e c => Q (e.charge (65 * rem) rem) (rem + c))) :
    CommitReach oracle (58 * rem + fuel) state Q := by
  induction rem generalizing u state Q with
  | zero => omega
  | succ rem' ih =>
    rw [show 58 * (rem' + 1) + fuel = 58 + (58 * rem' + fuel) by omega]
    apply commit_cap_inner_step oracle message salts h hh_lo hh_hi u (by omega) (58 * rem' + fuel) state
      hpc hx9 hx19 hx20 hx21 hx24 hx25 hx26 hx27 hheap_prev hheap_cur hsalts hio_hi
    intro s' hpc' hx9' hx19' hx20' hx21' hx24' hx25' hx26' hx27' hp' hc' hs' hio'
    cases rem' with
    | zero =>
      have hnot : ¬ (u + 1 < 2 ^ (DEPTH - h)) := by omega
      simp only [hnot, ↓reduceIte] at hpc'
      simp only [Nat.mul_zero, Nat.zero_add]
      refine commitReach_mono (hcont s' hpc' hx9' hx19' hx21' hx24' hx25' hx26' (fun h' hh' v hv => by
        by_cases heq : h' = h
        · subst heq; exact hc' v (by omega)
        · exact hp' h' (by omega) v hv) hs' hio') ?_
      intro e c hq; simpa only [Nat.mul_one] using hq
    | succ rem'' =>
      have hlt : u + 1 < 2 ^ (DEPTH - h) := by omega
      simp only [hlt, ↓reduceIte] at hpc'
      apply ih (u + 1) (by omega) (by omega) s' hpc' hx9' hx19' hx20' hx21' hx24' hx25' hx26' hx27' hp' hc' hs' hio'
      intro s'' hpc'' hx9'' hx19'' hx21'' hx24'' hx25'' hx26'' hheap'' hs'' hio''
      refine commitReach_mono (hcont s'' hpc'' hx9'' hx19'' hx21'' hx24'' hx25'' hx26'' hheap'' hs'' hio'') ?_
      intro e c hq
      simp only [charge_charge] at hq ⊢
      simpa only [show 65 * (rem'' + 1) + 65 = 65 * (rem'' + 1 + 1) by omega,
        show rem'' + 1 + 1 = rem'' + 1 + 1 by rfl, Nat.add_assoc, Nat.add_comm 1] using hq

private def levelRangeNodes : Nat → Nat → Nat
  | _, 0 => 0
  | h, n + 1 => 2 ^ (DEPTH - h) + levelRangeNodes (h + 1) n

private theorem commit_phase3_outer (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (n h : Nat) (hh_lo : CAP_START ≤ h) (hsum : h + n = DEPTH)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 75))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 DEPTH)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hheap : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (1 + 6 * n + 58 * levelRangeNodes h n + (52 + fuel)) state (fun exec calls =>
      exec.exit = .success ∧
      exec.cycles = 1 + 6 * n + 65 * levelRangeNodes h n + 59 ∧
      exec.oracleCalls = levelRangeNodes h n + 1 ∧
      calls = levelRangeNodes h n + 1 ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  induction n generalizing h state with
  | zero =>
    have hhD : h = DEPTH := by omega
    subst hhD
    simp only [levelRangeNodes, Nat.mul_zero, Nat.add_zero]
    rw [show 1 + (52 + fuel) = (52 + fuel) + 1 by omega]
    apply commitReach_single (.BGEU .x24 .x25 0x6c#13) (by decide) dm_cap_bgeu (by simp) state hpc rfl
    let sBr := execInstrBr state (.BGEU .x24 .x25 0x6c#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 102) := by
      have hult : BitVec.ult (BitVec.ofNat 64 DEPTH) (BitVec.ofNat 64 DEPTH) = false :=
        c_ult_of_ge (by rw [depth_eq]; omega) (by rw [depth_eq]; omega) le_rfl
      simp only [sBr, execInstrBr, hx24, hx25, hpc, hult, Bool.false_eq_true, not_false_eq_true,
        ↓reduceIte, setPC_pc, show signExtend13 0x6c#13 = BitVec.ofNat 64 108 by decide, c_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    refine commitReach_mono (commit_phase4 oracle message salts fuel sBr hBr_pc
      ((getReg_execInstrBr_of_ne state _ .x9 (by decide)).trans hx9)
      ((getReg_execInstrBr_of_ne state _ .x21 (by decide)).trans hx21)
      ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26)
      (fun h' hh' v hv => (readBuffer_32_congr sBr state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len hh' hv; omega)
        (fun _ _ => hBr_mem _)).trans (hheap h' hh' v hv))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sBr state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hBr_mem _)).trans (hsalts i b hb))
      (hio_hi.of_mem_outside8 (fun a _ => hBr_mem a))) ?_
    intro e c ⟨h1, h2, h3, h4, h5⟩
    simp only [instructionCycles, Execution.charge]
    exact ⟨h1, by omega, by omega, by omega, h5⟩
  | succ n' ih =>
    have hh_lt : h < DEPTH := by omega
    have hpow_pos : 1 ≤ 2 ^ (DEPTH - h) := Nat.one_le_two_pow
    simp only [levelRangeNodes]
    rw [show 1 + 6 * (n' + 1) + 58 * (2 ^ (DEPTH - h) + levelRangeNodes (h + 1) n') + (52 + fuel) =
      ((2 + (58 * 2 ^ (DEPTH - h) + (2 + ((1 + 6 * n' + 58 * levelRangeNodes (h + 1) n' + (52 + fuel)) + 1))))) + 1 by omega]
    apply commitReach_single (.BGEU .x24 .x25 0x6c#13) (by decide) dm_cap_bgeu (by simp) state hpc rfl
    let sB := execInstrBr state (.BGEU .x24 .x25 0x6c#13)
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 76) := by
      have hult : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 DEPTH) = true :=
        c_ult_of_lt (by rw [depth_eq] at hh_lt; omega) (by rw [depth_eq]; omega) hh_lt
      simp only [sB, execInstrBr, hx24, hx25, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hB_reg : ∀ r, sB.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hB_mem : ∀ a, sB.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sSt := commitLevelStartBlock.foldl execInstrBr sB
    apply commitReach_linear commitLevelStartBlock bm_cap_start (by decide) (by decide) sB hB_pc
      (fun i hi => by simp only [commitLevelStartBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 78) := by
      rw [pc_foldl_linear commitLevelStartBlock sB (by decide), hB_pc, ← BitVec.ofNat_add]; rfl
    have hSt_reg : ∀ r, r ∉ [.x20, .x27] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved commitLevelStartBlock sB r
        (reg_not_in_block commitLevelStartBlock [.x20, .x27] (by decide) r hr)).trans (hB_reg r)
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x21 [] commitLevelStartBlock sB a (by decide) (by simp)).trans (hB_mem a)
    have hSt_x20 : sSt.getReg .x20 = BitVec.ofNat 64 (heapSlot h 0) := by
      simp only [sSt, commitLevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hB_reg, hx19, c_se12_0, bv64_add_zero]
      exact congrArg (BitVec.ofNat 64) (by unfold heapSlot; omega)
    have hSt_x27 : sSt.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) := by
      simp only [sSt, commitLevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hB_reg, hx19, sh1_toNat, c_ofNat_shl]
      exact congrArg (BitVec.ofNat 64) (by omega)
    apply commit_cap_inner_loop oracle message salts h hh_lo hh_lt (2 ^ (DEPTH - h)) 0 hpow_pos (by omega) _ sSt
      hSt_pc ((hSt_reg .x9 (by decide)).trans hx9) ((hSt_reg .x19 (by decide)).trans hx19) hSt_x20
      ((hSt_reg .x21 (by decide)).trans hx21) ((hSt_reg .x24 (by decide)).trans hx24)
      ((hSt_reg .x25 (by decide)).trans hx25) ((hSt_reg .x26 (by decide)).trans hx26) hSt_x27
      (fun h' hh' v hv => (readBuffer_32_congr sSt state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len (by omega) hv; omega)
        (fun _ _ => hSt_mem _)).trans (hheap h' hh' v hv))
      (fun _ hv => absurd hv (Nat.not_lt_zero _))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sSt state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hSt_mem _)).trans (hsalts i b hb))
      (hio_hi.of_mem_outside8 (fun a _ => hSt_mem a))
    intro sMid hMid_pc hMid_9 hMid_19 hMid_21 hMid_24 hMid_25 hMid_26 hMid_heap hMid_salts hMid_io
    let sNx := commitLevelNextBlock.foldl execInstrBr sMid
    let sJ := execInstrBr sNx (.JAL .x0 0x1fff98#21)
    apply commitReach_linear commitLevelNextBlock bm_cap_next (by decide) (by decide) sMid hMid_pc
      (fun i hi => by simp only [commitLevelNextBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have hNx_pc : sNx.pc = BitVec.ofNat 64 (0x1000 + 4 * 101) := by
      rw [pc_foldl_linear commitLevelNextBlock sMid (by decide), hMid_pc, ← BitVec.ofNat_add]; rfl
    apply commitReach_single (.JAL .x0 0x1fff98#21) (by decide) dm_cap_jal_loop (by simp) sNx hNx_pc rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 75) := by
      simp only [sJ, execInstrBr, setPC_pc, hNx_pc]
      rw [show signExtend21 0x1fff98#21 = BitVec.ofNat 64 (2 ^ 64 - 104) by decide, c_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x0, .x19, .x24] → sJ.getReg r = sMid.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sNx _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
        (foldl_execInstrBr_getReg_preserved commitLevelNextBlock sMid r
          (reg_not_in_block commitLevelNextBlock [.x19, .x24] (by decide) r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))))
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (h + 1) := by
      rw [getReg_execInstrBr_of_ne sNx _ .x24 (by decide)]
      simp only [sNx, commitLevelNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hMid_24, c_se12_1, c_ofNat_add]
    have hJ_x19 : sJ.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - (h + 1))) := by
      rw [getReg_execInstrBr_of_ne sNx _ .x19 (by decide)]
      have hpow_bd : 2 ^ (DEPTH - h) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by rw [depth_eq]; omega)
      simp only [sNx, commitLevelNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hMid_19, sh1_toNat, c_ofNat_shr _ 1 hpow_bd]
      have hdiv : 2 ^ (DEPTH - h) / 2 ^ 1 = 2 ^ (DEPTH - (h + 1)) := by
        have heq : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      rw [hdiv]
    have hJ_mem : ∀ a, sJ.getMem a = sMid.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sNx _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x21 [] commitLevelNextBlock sMid a (by decide) (by simp))
    refine commitReach_mono (ih (h + 1) (by omega) (by omega) sJ hJ_pc
      ((hJ_reg .x9 (by decide)).trans hMid_9) hJ_x19
      ((hJ_reg .x21 (by decide)).trans hMid_21) hJ_x24
      ((hJ_reg .x25 (by decide)).trans hMid_25)
      ((hJ_reg .x26 (by decide)).trans hMid_26)
      (fun h' hh' v hv => (readBuffer_32_congr sJ sMid _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len (by omega) hv; omega)
        (fun _ _ => hJ_mem _)).trans (hMid_heap h' (by omega) v hv))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sJ sMid b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hJ_mem _)).trans (hMid_salts i b hb))
      (hMid_io.of_mem_outside8 (fun a _ => hJ_mem a))) ?_
    intro e c ⟨h1, h2, h3, h4, h5⟩
    have hcy1 : blockCycles commitLevelStartBlock = 2 := rfl
    have hcy2 : blockCycles commitLevelNextBlock = 2 := rfl
    simp only [hcy1, hcy2, instructionCycles, Execution.charge]
    exact ⟨h1, by omega, by omega, by omega, h5⟩

private theorem commit_phase3 (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 74))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - CAP_START)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 CAP_START)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hheap : ∀ h' < CAP_START, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (14776 + (52 + fuel)) state (fun exec calls =>
      exec.exit = .success ∧ exec.cycles = 16554 + 59 ∧
      exec.oracleCalls = 254 + 1 ∧ calls = 254 + 1 ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  have hnodes : levelRangeNodes CAP_START 7 = 254 := by decide
  rw [show 14776 + (52 + fuel) = (1 + 6 * 7 + 58 * levelRangeNodes CAP_START 7 + (52 + fuel)) + 1 by
    rw [hnodes]; omega]
  apply commitReach_single (.ADDI .x25 .x0 24#12) (by decide) dm_cap_init (by simp) state hpc rfl
  let s1 := execInstrBr state (.ADDI .x25 .x0 24#12)
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 75) := by
    simp only [s1, execInstrBr, setPC_pc, hpc, pc_add_4]
  have h1_x25 : s1.getReg .x25 = BitVec.ofNat 64 DEPTH := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, c_se12_24, BitVec.zero_add]; rfl
  have h1_mem : ∀ a, s1.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
  refine commitReach_mono (commit_phase3_outer oracle message salts 7 CAP_START le_rfl (by decide) fuel s1
    h1_pc ((getReg_execInstrBr_of_ne state _ .x9 (by decide)).trans hx9)
    ((getReg_execInstrBr_of_ne state _ .x19 (by decide)).trans hx19)
    ((getReg_execInstrBr_of_ne state _ .x21 (by decide)).trans hx21)
    ((getReg_execInstrBr_of_ne state _ .x24 (by decide)).trans hx24) h1_x25
    ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26)
    (fun h' hh' v hv => (readBuffer_32_congr s1 state _ (by unfold COMMIT_TRAP_BASE; omega)
      (fun _ _ => h1_mem _)).trans (hheap h' hh' v hv))
    (fun i b hb => (maskSaltByte_eq_of_getMem_eq s1 state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (h1_mem _)).trans (hsalts i b hb))
    (hio_hi.of_mem_outside8 (fun a _ => h1_mem a))) ?_
  intro e c ⟨h1, h2, h3, h4, h5⟩
  rw [hnodes] at h2 h3 h4
  simp only [instructionCycles, Execution.charge]
  exact ⟨h1, by omega, by omega, by omega, h5⟩

/-! ### Phase 2: Low Internal Levels (`h = 1..16`, `45..73`, `1,912,573,540` steps, `2,550,098,020` cy, `83,884,800` calls) -/

private theorem commit_low_inner_step (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh_lo : 1 ≤ h) (hh_hi : h < CAP_START)
    (u : Nat) (hu : u < 2 ^ (DEPTH - h))
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 51))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (heapSlot h u))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 CAP_START)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)))
    (hheap_prev : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hheap_cur : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state)
    {Q : Execution → Nat → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < 2 ^ (DEPTH - h) then 51 else 71)) →
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x20 = BitVec.ofNat 64 (heapSlot h (u + 1)) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x22 = 17#64 →
      s'.getReg .x24 = BitVec.ofNat 64 h →
      s'.getReg .x25 = BitVec.ofNat 64 CAP_START →
      s'.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE →
      s'.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) →
      (∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) →
      (∀ v < u + 1,
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v) →
      (∀ i : Index, ∀ b < 15,
        maskSaltByte b (s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
          ((0#3) ++ salts i).extractLsb' (8 * b) 8) →
      ZeroIOHi s' →
      CommitReach oracle fuel s' (fun e c => Q (e.charge 122 5) (5 + c))) :
    CommitReach oracle (84 + fuel) state Q := by
  let leafFn := honestLeafFn oracle.compression message salts
  have hh_D : h < DEPTH := by rw [cap_eq] at hh_hi; rw [depth_eq]; omega
  have hslot_lt : heapSlot h u < 2 * LENGTH := heapSlot_lt_2len hh_D hu
  have hchild_exp : 2 ^ (DEPTH - (h - 1)) = 2 * 2 ^ (DEPTH - h) := by
    have heq : DEPTH - (h - 1) = (DEPTH - h) + 1 := by rw [depth_eq] at *; omega
    rw [heq, Nat.pow_succ]; omega
  have hslotL : 2 * heapSlot h u = heapSlot (h - 1) (2 * u) := by
    unfold heapSlot; rw [hchild_exp]; omega
  have hslotR : 2 * heapSlot h u + 1 = heapSlot (h - 1) (2 * u + 1) := by
    unfold heapSlot; rw [hchild_exp]; omega
  have hslotL_lt : heapSlot (h - 1) (2 * u) < 2 * LENGTH :=
    heapSlot_lt_2len (by omega) (by rw [hchild_exp]; omega)
  have hslotR_lt : heapSlot (h - 1) (2 * u + 1) < 2 * LENGTH :=
    heapSlot_lt_2len (by omega) (by rw [hchild_exp]; omega)
  let Lptr := COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * u)
  let Rptr := COMMIT_TRAP_BASE + 32 * heapSlot (h - 1) (2 * u + 1)
  let dstPtr := COMMIT_TRAP_BASE + 32 * heapSlot h u
  let sPre := commitLowPrePairBlock.foldl execInstrBr state
  let sJal1 := execInstrBr sPre (.JAL .x1 0x378#21)
  have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 55) := by
    rw [pc_foldl_linear commitLowPrePairBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitLowPrePairBlock state a (by decide) (by simp)
  have hPre_reg : ∀ r, r ∉ [.x6, .x14, .x15, .x16] → sPre.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLowPrePairBlock state r
      (reg_not_in_block commitLowPrePairBlock [.x6, .x14, .x15, .x16] (by decide) r hr)
  have hPre_args : sPre.getReg .x15 = BitVec.ofNat 64 Lptr ∧
      sPre.getReg .x16 = BitVec.ofNat 64 Rptr ∧
      sPre.getReg .x14 = BitVec.ofNat 64 (h + 15) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [sPre, commitLowPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx9, sh6_toNat, c_ofNat_shl, c_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [Lptr, ← hslotL]; omega)
    · simp only [sPre, commitLowPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx9, c_se12_32, sh6_toNat, c_ofNat_shl, c_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [Rptr, ← hslotR]; omega)
    · simp only [sPre, commitLowPrePairBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx24, c_se12_15, c_ofNat_add]
  have hJal1_pc : sJal1.pc = BitVec.ofNat 64 (0x1000 + 4 * (117 + 160)) := by
    simp only [sJal1, execInstrBr, setPC_pc, hPre_pc]
    rw [show signExtend21 0x378#21 = BitVec.ofNat 64 888 by decide, c_ofNat_add]
  have hJal1_x1 : sJal1.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 56) := by
    simp only [sJal1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hPre_pc, pc_add_4]
  have hJal1_mem : ∀ a, sJal1.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPre _ a rfl).trans (hPre_mem a)
  have hJal1_L : readBuffer sJal1 Lptr 32 = treeNode oracle.compression leafFn (h - 1) (2 * u) :=
    (readBuffer_32_congr sJal1 state Lptr (by unfold Lptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (fun _ _ => hJal1_mem _)).trans (hheap_prev (h - 1) (by omega) (2 * u) (by rw [hchild_exp]; omega))
  have hJal1_R : readBuffer sJal1 Rptr 32 = treeNode oracle.compression leafFn (h - 1) (2 * u + 1) :=
    (readBuffer_32_congr sJal1 state Rptr (by unfold Rptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (fun _ _ => hJal1_mem _)).trans (hheap_prev (h - 1) (by omega) (2 * u + 1) (by rw [hchild_exp]; omega))
  have hL_clean : (readBuffer sJal1 Lptr 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal1_L]; exact treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) (2 * u)
  have hR_clean : (readBuffer sJal1 Rptr 32).extractLsb' 248 8 = 0#8 := by
    rw [hJal1_R]; exact treeNode_clean248 _ _ (honestLeafFn_clean248 _ _ _) (h - 1) (by omega) (2 * u + 1)
  rw [show 84 + fuel = commitLowPrePairBlock.length + ((37 + (commitLowPreHardBlock.length + ((27 + (2 + (8 + ((fuel + 1) + 1)))) + 1))) + 1) by
    change 84 + fuel = 4 + ((37 + (2 + ((27 + (2 + (8 + ((fuel + 1) + 1)))) + 1))) + 1); omega]
  apply commitReach_linear commitLowPrePairBlock bm_low_prepair (by decide) (by decide) state hpc
    (fun i hi => by simp only [commitLowPrePairBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  apply commitReach_single (.JAL .x1 0x378#21) (by decide) dm_low_jal_pair (by simp) sPre hPre_pc rfl
  obtain ⟨sR1, hR1_post, hR1_run⟩ := sub_pack_pair31_oracle CommitGolf.Artifact.commitCode
    (decode 8 CommitGolf.Artifact.commitData) 117 commit_has_core_subroutines (by decide) sJal1 hJal1_pc
    ((getReg_execInstrBr_of_ne sPre _ .x21 (by decide)).trans ((hPre_reg .x21 (by decide)).trans hx21))
    Lptr Rptr (h + 15)
    (by unfold Lptr COMMIT_TRAP_BASE; omega) (by unfold Lptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (by unfold Rptr COMMIT_TRAP_BASE; omega) (by unfold Rptr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (fun j hj k hk => heap_word_ne_io hslotL_lt hj hk)
    (fun j hj k hk => heap_word_ne_io hslotR_lt hj hk)
    ((getReg_execInstrBr_of_ne sPre _ .x15 (by decide)).trans hPre_args.1)
    ((getReg_execInstrBr_of_ne sPre _ .x16 (by decide)).trans hPre_args.2.1)
    ((getReg_execInstrBr_of_ne sPre _ .x14 (by decide)).trans hPre_args.2.2) (by unfold CAP_START at *; omega)
    hL_clean hR_clean (hio_hi.of_mem_outside8 (fun a _ => hJal1_mem a)) oracle
  apply commitReach_of_oracle_step (hR1_run _ true)
  let dPair := oracle.compression (packPair31 (readBuffer sJal1 Lptr 32) (readBuffer sJal1 Rptr 32) (BitVec.ofNat 8 (h + 15)))
  have hR1_pc : sR1.pc = BitVec.ofNat 64 (0x1000 + 4 * 56) := by
    rw [hR1_post.2.1, hJal1_x1, c_mask4 _ (by decide) (by decide)]
  have hR1_reg : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] →
      sR1.getReg r = state.getReg r := fun r hr =>
    (hR1_post.2.2.2.2 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))).trans
      ((getReg_execInstrBr_of_ne sPre _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; apply hr; subst hm; simp)).trans
        (hPre_reg r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))))
  let sPre2 := commitLowPreHardBlock.foldl execInstrBr sR1
  let sJal2 := execInstrBr sPre2 (.JAL .x1 0x300#21)
  apply commitReach_linear commitLowPreHardBlock bm_low_prehard (by decide) (by decide) sR1 hR1_pc
    (fun i hi => by simp only [commitLowPreHardBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hPre2_pc : sPre2.pc = BitVec.ofNat 64 (0x1000 + 4 * 58) := by
    rw [pc_foldl_linear commitLowPreHardBlock sR1 (by decide), hR1_pc, ← BitVec.ofNat_add]; rfl
  have hPre2_mem : ∀ a, sPre2.getMem a = sR1.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitLowPreHardBlock sR1 a (by decide) (by simp)
  have hPre2_reg : ∀ r, r ≠ .x14 → sPre2.getReg r = sR1.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLowPreHardBlock sR1 r
      (reg_not_in_block commitLowPreHardBlock [.x14] (by decide) r (by simpa using hr))
  have hPre2_x14 : sPre2.getReg .x14 = BitVec.ofNat 64 (32 + 4 * h) := by
    simp only [sPre2, commitLowPreHardBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hR1_reg .x24 (by decide), hx24, c_se12_32, sh2_toNat, c_ofNat_shl, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  apply commitReach_single (.JAL .x1 0x300#21) (by decide) dm_low_jal_hard (by simp) sPre2 hPre2_pc rfl
  have hJal2_pc : sJal2.pc = BitVec.ofNat 64 (0x1000 + 4 * (117 + 133)) := by
    simp only [sJal2, execInstrBr, setPC_pc, hPre2_pc]
    rw [show signExtend21 0x300#21 = BitVec.ofNat 64 768 by decide, c_ofNat_add]
  have hJal2_x1 : sJal2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 59) := by
    simp only [sJal2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hPre2_pc, pc_add_4]
  have hJal2_mem : ∀ a, sJal2.getMem a = sR1.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPre2 _ a rfl).trans (hPre2_mem a)
  have hJal2_io : readBuffer sJal2 SCRATCH_IO 32 = dPair := by
    rw [readBuffer_32_eq_ofWords4 sJal2 SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    have h0 := (hJal2_mem _).trans (hR1_post.2.2.1 0 (by decide))
    have h1 := (hJal2_mem _).trans (hR1_post.2.2.1 1 (by decide))
    have h2 := (hJal2_mem _).trans (hR1_post.2.2.1 2 (by decide))
    have h3 := (hJal2_mem _).trans (hR1_post.2.2.1 3 (by decide))
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, h1, h2, h3]; exact ofWords4_wordOf256 dPair
  obtain ⟨sR2, hR2_post, hR2_run⟩ := sub_harden4_oracle CommitGolf.Artifact.commitCode
    (decode 8 CommitGolf.Artifact.commitData) 117 commit_has_core_subroutines (by decide) sJal2 hJal2_pc
    ((getReg_execInstrBr_of_ne sPre2 _ .x21 (by decide)).trans ((hPre2_reg .x21 (by decide)).trans ((hR1_reg .x21 (by decide)).trans hx21)))
    ((getReg_execInstrBr_of_ne sPre2 _ .x22 (by decide)).trans ((hPre2_reg .x22 (by decide)).trans ((hR1_reg .x22 (by decide)).trans hx22)))
    (hR1_post.1.transfer (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (getReg_execInstrBr_of_ne sPre2 (.JAL .x1 0x300#21) _ (by decide)).trans (hPre2_reg _ (by decide))))
    ((hio_hi.of_mem_outside8 (fun a _ => hJal1_mem a)).of_mem_outside8 (fun a hne => (hJal2_mem a).trans (hR1_post.2.2.2.1 a hne)))
    (32 + 4 * h) (by unfold CAP_START at *; omega)
    ((getReg_execInstrBr_of_ne sPre2 _ .x14 (by decide)).trans hPre2_x14) oracle
  apply commitReach_of_oracle_step (hR2_run _ true)
  have hNodeEq : harden4 oracle.compression (readBuffer sJal2 SCRATCH_IO 32) (32 + 4 * h) =
      treeNode oracle.compression leafFn h u := by
    have hh1 : h = (h - 1) + 1 := by omega
    conv_rhs => rw [hh1, treeNode, ← hh1]
    unfold parentDigest
    simp only [hh_hi, ↓reduceIte, hJal2_io, dPair, hJal1_L, hJal1_R]
    rw [show 0x10 + (h - 1) = h + 15 by omega, show 0x20 + 4 * h = 32 + 4 * h by omega]
  have hR2_pc : sR2.pc = BitVec.ofNat 64 (0x1000 + 4 * 59) := by
    rw [hR2_post.1, hJal2_x1, c_mask4 _ (by decide) (by decide)]
  have hR2_reg : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] →
      sR2.getReg r = state.getReg r := fun r hr =>
    (hR2_post.2.2.2 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))).trans
      ((getReg_execInstrBr_of_ne sPre2 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; apply hr; subst hm; simp)).trans
        ((hPre2_reg r (by intro h; subst h; exact hr (by decide))).trans (hR1_reg r hr)))
  let sDst := commitNodeDstBlock.foldl execInstrBr sR2
  apply commitReach_linear commitNodeDstBlock bm_low_dst (by decide) (by decide) sR2 hR2_pc
    (fun i hi => by simp only [commitNodeDstBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hDst_pc : sDst.pc = BitVec.ofNat 64 (0x1000 + 4 * 61) := by
    rw [pc_foldl_linear commitNodeDstBlock sR2 (by decide), hR2_pc, ← BitVec.ofNat_add]; rfl
  have hDst_x23 : sDst.getReg .x23 = BitVec.ofNat 64 dstPtr := by
    simp only [sDst, commitNodeDstBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hR2_reg .x20 (by decide), hx20, hR2_reg .x9 (by decide), hx9, sh5_toNat, c_ofNat_shl, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [dstPtr]; omega)
  have hDst_mem : ∀ a, sDst.getMem a = sR2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitNodeDstBlock sR2 a (by decide) (by simp)
  have hDst_reg : ∀ r, r ∉ [.x6, .x23] → sDst.getReg r = sR2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitNodeDstBlock sR2 r
      (reg_not_in_block commitNodeDstBlock [.x6, .x23] (by decide) r hr)
  have hcp := copy4Block_spec .x23 (Or.inl rfl) sDst dstPtr
    (treeNode oracle.compression leafFn h u)
    ((hDst_reg .x21 (by decide)).trans ((hR2_reg .x21 (by decide)).trans hx21))
    hDst_x23 (by unfold dstPtr COMMIT_TRAP_BASE; omega)
    (by unfold dstPtr COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (fun j hj k hk => heap_word_ne_io hslot_lt hj (by omega))
    (fun k hk => by rw [hDst_mem, hR2_post.2.1 k hk, hNodeEq])
  let sCp := (copy4Block .x23).foldl execInstrBr sDst
  let sInc := execInstrBr sCp (.ADDI .x20 .x20 1#12)
  let sEnd := execInstrBr sInc (.BLTU .x20 .x27 0x1fb4#13)
  apply commitReach_linear (copy4Block .x23) bm_low_copy (by decide) (by decide) sDst hDst_pc hcp.1
  have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 69) := by
    rw [pc_foldl_linear (copy4Block .x23) sDst (by decide), hDst_pc, ← BitVec.ofNat_add]; rfl
  apply commitReach_single (.ADDI .x20 .x20 1#12) (by decide) dm_low_inc (by simp) sCp hCp_pc rfl
  have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 70) := by
    simp only [sInc, execInstrBr, setPC_pc, hCp_pc, pc_add_4]
  apply commitReach_single (.BLTU .x20 .x27 0x1fb4#13) (by decide) dm_low_bltu (by simp) sInc hInc_pc rfl
  have hpres_reg : ∀ r, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x23, .x28, .x29, .x30, .x31] →
      sEnd.getReg r = state.getReg r := fun r hr => by
    have hne20 : r ≠ .x20 := by intro h; subst h; exact hr (by decide)
    have hne6 : r ≠ .x6 := by intro h; subst h; exact hr (by decide)
    have hne623 : r ∉ [.x6, .x23] := fun hm => hr (mem_subset_of_all _ _ (by decide) hm)
    have hneR : r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] :=
      fun hm => hr (mem_subset_of_all _ _ (by decide) hm)
    exact (getReg_execInstrBr_of_ne sInc _ r (by simp [instrDestReg])).trans
      ((getReg_execInstrBr_of_ne sCp _ r (by simp [instrDestReg, hne20.symm])).trans
        ((hcp.2.2.2 r hne6).trans ((hDst_reg r hne623).trans (hR2_reg r hneR))))
  have hInc_x20 : sInc.getReg .x20 = BitVec.ofNat 64 (heapSlot h (u + 1)) := by
    have hCp20 : sCp.getReg .x20 = BitVec.ofNat 64 (heapSlot h u) :=
      (hcp.2.2.2 .x20 (by decide)).trans ((hDst_reg .x20 (by decide)).trans ((hR2_reg .x20 (by decide)).trans hx20))
    simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp20, c_se12_1, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold heapSlot; omega)
  have hInc_x27 : sInc.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) :=
    (getReg_execInstrBr_of_ne sCp _ .x27 (by decide)).trans
      ((hcp.2.2.2 .x27 (by decide)).trans ((hDst_reg .x27 (by decide)).trans ((hR2_reg .x27 (by decide)).trans hx27)))
  have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < 2 ^ (DEPTH - h) then 51 else 71)) := by
    have hbd1 : heapSlot h (u + 1) < 2 ^ 64 := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by have := depth_eq; omega)
      unfold heapSlot at *; omega
    have hbd2 : 2 * 2 ^ (DEPTH - h) < 2 ^ 64 := by
      have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by have := depth_eq; omega)
      omega
    simp only [sEnd, execInstrBr, hInc_x20, hInc_x27, hInc_pc]
    by_cases hlt : u + 1 < 2 ^ (DEPTH - h)
    · have hult : BitVec.ult (BitVec.ofNat 64 (heapSlot h (u + 1))) (BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h))) = true :=
        c_ult_of_lt hbd1 hbd2 (by unfold heapSlot; omega)
      simp only [hlt, hult, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x1fb4#13 = BitVec.ofNat 64 (2 ^ 64 - 76) by decide, c_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    · have hult : BitVec.ult (BitVec.ofNat 64 (heapSlot h (u + 1))) (BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h))) = false :=
        c_ult_of_ge hbd1 hbd2 (by unfold heapSlot; omega)
      simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
  have hEnd_mem : ∀ a, sEnd.getMem a = sCp.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sInc _ a rfl).trans (getMem_execInstrBr_of_no_write sCp _ a rfl)
  have hEnd_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) →
      (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sEnd.getMem a = state.getMem a := fun a hdst hio =>
    (hEnd_mem a).trans ((hcp.2.2.1 a hdst).trans ((hDst_mem a).trans
      ((hR2_post.2.2.1 a hio).trans ((hJal2_mem a).trans ((hR1_post.2.2.2.1 a hio).trans (hJal1_mem a))))))
  refine commitReach_mono (hcont sEnd hEnd_pc
    ((hpres_reg .x9 (by decide)).trans hx9)
    ((hpres_reg .x19 (by decide)).trans hx19)
    ((getReg_execInstrBr_of_ne sInc _ .x20 (by decide)).trans hInc_x20)
    ((hpres_reg .x21 (by decide)).trans hx21)
    ((hpres_reg .x22 (by decide)).trans hx22)
    ((hpres_reg .x24 (by decide)).trans hx24)
    ((hpres_reg .x25 (by decide)).trans hx25)
    ((hpres_reg .x26 (by decide)).trans hx26)
    ((hpres_reg .x27 (by decide)).trans hx27)
    (fun h' hh' v hv => by
      have hne := heapSlot_ne_of_lt (u1 := v) hh' (by omega) hu
      have hsl := heapSlot_lt_2len (u := v) (by omega) hv
      exact (readBuffer_32_congr sEnd state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (fun j hj => hEnd_mem_out _ (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne)
          (fun k hk => heap_word_ne_io hsl hj hk))).trans (hheap_prev h' hh' v hv))
    (fun v hv => by
      by_cases hvu : v = u
      · subst hvu
        exact (readBuffer_32_congr sEnd sCp dstPtr (by unfold dstPtr COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun _ _ => hEnd_mem _)).trans hcp.2.1
      · have hne := heapSlot_ne_same (h := h) hvu
        have hsl := heapSlot_lt_2len (u := v) hh_D (by omega)
        exact (readBuffer_32_congr sEnd state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun j hj => hEnd_mem_out _ (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne)
            (fun k hk => heap_word_ne_io hsl hj hk))).trans (hheap_cur v (by omega)))
    (fun i b hb => by
      have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
        have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
      exact (maskSaltByte_eq_of_getMem_eq sEnd state b _ ha_lt
        (hEnd_mem_out _ (fun k hk => salt_dw_ne_heap_word hb hslot_lt hk)
          (fun k hk => salt_dw_ne_io hb hk))).trans (hsalts i b hb))
    (fun k hk1 hk2 => (hEnd_mem_out _ (fun j hj => io_hi_ne_heap_word hslot_lt hj hk1 hk2)
      (fun j hj => io_hi_ne_io_lo hj hk1 hk2)).trans (hio_hi k hk1 hk2))) ?_
  intro e c hq
  have hcy0 : blockCycles commitLowPrePairBlock = 4 := rfl
  have hcy1 : blockCycles commitLowPreHardBlock = 2 := rfl
  have hcy2 : blockCycles commitNodeDstBlock = 2 := rfl
  have hcy3 : blockCycles (copy4Block .x23) = 8 := rfl
  simp only [charge_charge, hcy0, hcy1, hcy2, hcy3, instructionCycles] at hq ⊢
  simpa only [← Nat.add_assoc] using hq

private theorem commit_low_inner_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h : Nat) (hh_lo : 1 ≤ h) (hh_hi : h < CAP_START)
    (rem u : Nat) (hrem : 1 ≤ rem) (hsum : u + rem = 2 ^ (DEPTH - h))
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 51))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (heapSlot h u))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 CAP_START)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)))
    (hheap_prev : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hheap_cur : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state)
    {Q : Execution → Nat → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 71) →
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE →
      s'.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x22 = 17#64 →
      s'.getReg .x24 = BitVec.ofNat 64 h →
      s'.getReg .x25 = BitVec.ofNat 64 CAP_START →
      s'.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE →
      (∀ h' ≤ h, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v) →
      (∀ i : Index, ∀ b < 15,
        maskSaltByte b (s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
          ((0#3) ++ salts i).extractLsb' (8 * b) 8) →
      ZeroIOHi s' →
      CommitReach oracle fuel s' (fun e c => Q (e.charge (122 * rem) (5 * rem)) (5 * rem + c))) :
    CommitReach oracle (84 * rem + fuel) state Q := by
  induction rem generalizing u state Q with
  | zero => omega
  | succ rem' ih =>
    rw [show 84 * (rem' + 1) + fuel = 84 + (84 * rem' + fuel) by omega]
    apply commit_low_inner_step oracle message salts h hh_lo hh_hi u (by omega) (84 * rem' + fuel) state
      hpc hx9 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hheap_prev hheap_cur hsalts hio_hi
    intro s' hpc' hx9' hx19' hx20' hx21' hx22' hx24' hx25' hx26' hx27' hp' hc' hs' hio'
    cases rem' with
    | zero =>
      have hnot : ¬ (u + 1 < 2 ^ (DEPTH - h)) := by omega
      simp only [hnot, ↓reduceIte] at hpc'
      simp only [Nat.mul_zero, Nat.zero_add]
      refine commitReach_mono (hcont s' hpc' hx9' hx19' hx21' hx22' hx24' hx25' hx26' (fun h' hh' v hv => by
        by_cases heq : h' = h
        · subst heq; exact hc' v (by omega)
        · exact hp' h' (by omega) v hv) hs' hio') ?_
      intro e c hq; simpa only [Nat.mul_one] using hq
    | succ rem'' =>
      have hlt : u + 1 < 2 ^ (DEPTH - h) := by omega
      simp only [hlt, ↓reduceIte] at hpc'
      apply ih (u + 1) (by omega) (by omega) s' hpc' hx9' hx19' hx20' hx21' hx22' hx24' hx25' hx26' hx27' hp' hc' hs' hio'
      intro s'' hpc'' hx9'' hx19'' hx21'' hx22'' hx24'' hx25'' hx26'' hheap'' hs'' hio''
      refine commitReach_mono (hcont s'' hpc'' hx9'' hx19'' hx21'' hx22'' hx24'' hx25'' hx26'' hheap'' hs'' hio'') ?_
      intro e c hq
      simp only [charge_charge] at hq ⊢
      simpa only [show 122 * (rem'' + 1) + 122 = 122 * (rem'' + 1 + 1) by omega,
        show 5 * (rem'' + 1) + 5 = 5 * (rem'' + 1 + 1) by omega,
        show 5 + (5 * (rem'' + 1) + c) = 5 * (rem'' + 1 + 1) + c by omega] using hq

private theorem commit_phase2_outer (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (n h : Nat) (hh_lo : 1 ≤ h) (hsum : h + n = CAP_START)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 48))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 h)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 CAP_START)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hheap : ∀ h' < h, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h' v) 32 =
        treeNode oracle.compression (honestLeafFn oracle.compression message salts) h' v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (1 + 6 * n + 84 * levelRangeNodes h n + (14776 + (52 + fuel))) state (fun exec calls =>
      exec.exit = .success ∧
      exec.cycles = 1 + 6 * n + 122 * levelRangeNodes h n + (16554 + 59) ∧
      exec.oracleCalls = 5 * levelRangeNodes h n + (254 + 1) ∧
      calls = 5 * levelRangeNodes h n + (254 + 1) ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  induction n generalizing h state with
  | zero =>
    have hhC : h = CAP_START := by omega
    subst hhC
    simp only [levelRangeNodes, Nat.mul_zero, Nat.add_zero]
    rw [show 1 + (14776 + (52 + fuel)) = (14776 + (52 + fuel)) + 1 by omega]
    apply commitReach_single (.BGEU .x24 .x25 0x68#13) (by decide) dm_low_bgeu (by simp) state hpc rfl
    let sBr := execInstrBr state (.BGEU .x24 .x25 0x68#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 74) := by
      have hult : BitVec.ult (BitVec.ofNat 64 CAP_START) (BitVec.ofNat 64 CAP_START) = false :=
        c_ult_of_ge (by unfold CAP_START; omega) (by unfold CAP_START; omega) le_rfl
      simp only [sBr, execInstrBr, hx24, hx25, hpc, hult, Bool.false_eq_true, not_false_eq_true,
        ↓reduceIte, setPC_pc, show signExtend13 0x68#13 = BitVec.ofNat 64 104 by decide, c_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    refine commitReach_mono (commit_phase3 oracle message salts fuel sBr hBr_pc
      ((getReg_execInstrBr_of_ne state _ .x9 (by decide)).trans hx9)
      ((getReg_execInstrBr_of_ne state _ .x19 (by decide)).trans hx19)
      ((getReg_execInstrBr_of_ne state _ .x21 (by decide)).trans hx21)
      ((getReg_execInstrBr_of_ne state _ .x24 (by decide)).trans hx24)
      ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26)
      (fun h' hh' v hv => (readBuffer_32_congr sBr state _ (by unfold COMMIT_TRAP_BASE; omega)
        (fun _ _ => hBr_mem _)).trans (hheap h' hh' v hv))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sBr state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hBr_mem _)).trans (hsalts i b hb))
      (hio_hi.of_mem_outside8 (fun a _ => hBr_mem a))) ?_
    intro e c ⟨h1, h2, h3, h4, h5⟩
    simp only [instructionCycles, Execution.charge]
    exact ⟨h1, by omega, by omega, by omega, h5⟩
  | succ n' ih =>
    have hh_lt : h < CAP_START := by omega
    have hh_D : h < DEPTH := by rw [cap_eq] at hh_lt; rw [depth_eq]; omega
    have hpow_pos : 1 ≤ 2 ^ (DEPTH - h) := Nat.one_le_two_pow
    simp only [levelRangeNodes]
    rw [show 1 + 6 * (n' + 1) + 84 * (2 ^ (DEPTH - h) + levelRangeNodes (h + 1) n') + (14776 + (52 + fuel)) =
      ((2 + (84 * 2 ^ (DEPTH - h) + (2 + ((1 + 6 * n' + 84 * levelRangeNodes (h + 1) n' + (14776 + (52 + fuel))) + 1))))) + 1 by omega]
    apply commitReach_single (.BGEU .x24 .x25 0x68#13) (by decide) dm_low_bgeu (by simp) state hpc rfl
    let sB := execInstrBr state (.BGEU .x24 .x25 0x68#13)
    have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by
      have hult : BitVec.ult (BitVec.ofNat 64 h) (BitVec.ofNat 64 CAP_START) = true :=
        c_ult_of_lt (by unfold CAP_START at *; omega) (by unfold CAP_START; omega) hh_lt
      simp only [sB, execInstrBr, hx24, hx25, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hB_reg : ∀ r, sB.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hB_mem : ∀ a, sB.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sSt := commitLevelStartBlock.foldl execInstrBr sB
    apply commitReach_linear commitLevelStartBlock bm_low_start (by decide) (by decide) sB hB_pc
      (fun i hi => by simp only [commitLevelStartBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 51) := by
      rw [pc_foldl_linear commitLevelStartBlock sB (by decide), hB_pc, ← BitVec.ofNat_add]; rfl
    have hSt_reg : ∀ r, r ∉ [.x20, .x27] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved commitLevelStartBlock sB r
        (reg_not_in_block commitLevelStartBlock [.x20, .x27] (by decide) r hr)).trans (hB_reg r)
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x21 [] commitLevelStartBlock sB a (by decide) (by simp)).trans (hB_mem a)
    have hSt_x20 : sSt.getReg .x20 = BitVec.ofNat 64 (heapSlot h 0) := by
      simp only [sSt, commitLevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hB_reg, hx19, c_se12_0, bv64_add_zero]
      exact congrArg (BitVec.ofNat 64) (by unfold heapSlot; omega)
    have hSt_x27 : sSt.getReg .x27 = BitVec.ofNat 64 (2 * 2 ^ (DEPTH - h)) := by
      simp only [sSt, commitLevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hB_reg, hx19, sh1_toNat, c_ofNat_shl]
      exact congrArg (BitVec.ofNat 64) (by omega)
    apply commit_low_inner_loop oracle message salts h hh_lo hh_lt (2 ^ (DEPTH - h)) 0 hpow_pos (by omega) _ sSt
      hSt_pc ((hSt_reg .x9 (by decide)).trans hx9) ((hSt_reg .x19 (by decide)).trans hx19) hSt_x20
      ((hSt_reg .x21 (by decide)).trans hx21) ((hSt_reg .x22 (by decide)).trans hx22)
      ((hSt_reg .x24 (by decide)).trans hx24) ((hSt_reg .x25 (by decide)).trans hx25)
      ((hSt_reg .x26 (by decide)).trans hx26) hSt_x27
      (fun h' hh' v hv => (readBuffer_32_congr sSt state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len (by omega) hv; omega)
        (fun _ _ => hSt_mem _)).trans (hheap h' hh' v hv))
      (fun _ hv => absurd hv (Nat.not_lt_zero _))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sSt state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hSt_mem _)).trans (hsalts i b hb))
      (hio_hi.of_mem_outside8 (fun a _ => hSt_mem a))
    intro sMid hMid_pc hMid_9 hMid_19 hMid_21 hMid_22 hMid_24 hMid_25 hMid_26 hMid_heap hMid_salts hMid_io
    let sNx := commitLevelNextBlock.foldl execInstrBr sMid
    let sJ := execInstrBr sNx (.JAL .x0 0x1fff9c#21)
    apply commitReach_linear commitLevelNextBlock bm_low_next (by decide) (by decide) sMid hMid_pc
      (fun i hi => by simp only [commitLevelNextBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have hNx_pc : sNx.pc = BitVec.ofNat 64 (0x1000 + 4 * 73) := by
      rw [pc_foldl_linear commitLevelNextBlock sMid (by decide), hMid_pc, ← BitVec.ofNat_add]; rfl
    apply commitReach_single (.JAL .x0 0x1fff9c#21) (by decide) dm_low_jal_loop (by simp) sNx hNx_pc rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 48) := by
      simp only [sJ, execInstrBr, setPC_pc, hNx_pc]
      rw [show signExtend21 0x1fff9c#21 = BitVec.ofNat 64 (2 ^ 64 - 100) by decide, c_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x0, .x19, .x24] → sJ.getReg r = sMid.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sNx _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
        (foldl_execInstrBr_getReg_preserved commitLevelNextBlock sMid r
          (reg_not_in_block commitLevelNextBlock [.x19, .x24] (by decide) r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))))
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (h + 1) := by
      rw [getReg_execInstrBr_of_ne sNx _ .x24 (by decide)]
      simp only [sNx, commitLevelNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hMid_24, c_se12_1, c_ofNat_add]
    have hJ_x19 : sJ.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - (h + 1))) := by
      rw [getReg_execInstrBr_of_ne sNx _ .x19 (by decide)]
      have hpow_bd : 2 ^ (DEPTH - h) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by rw [depth_eq]; omega)
      simp only [sNx, commitLevelNextBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hMid_19, sh1_toNat, c_ofNat_shr _ 1 hpow_bd]
      have hdiv : 2 ^ (DEPTH - h) / 2 ^ 1 = 2 ^ (DEPTH - (h + 1)) := by
        have heq : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      rw [hdiv]
    have hJ_mem : ∀ a, sJ.getMem a = sMid.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sNx _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x21 [] commitLevelNextBlock sMid a (by decide) (by simp))
    refine commitReach_mono (ih (h + 1) (by omega) (by omega) sJ hJ_pc
      ((hJ_reg .x9 (by decide)).trans hMid_9) hJ_x19
      ((hJ_reg .x21 (by decide)).trans hMid_21) ((hJ_reg .x22 (by decide)).trans hMid_22)
      hJ_x24 ((hJ_reg .x25 (by decide)).trans hMid_25)
      ((hJ_reg .x26 (by decide)).trans hMid_26)
      (fun h' hh' v hv => (readBuffer_32_congr sJ sMid _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len (by omega) hv; omega)
        (fun _ _ => hJ_mem _)).trans (hMid_heap h' (by omega) v hv))
      (fun i b hb => (maskSaltByte_eq_of_getMem_eq sJ sMid b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
        (hJ_mem _)).trans (hMid_salts i b hb))
      (hMid_io.of_mem_outside8 (fun a _ => hJ_mem a))) ?_
    intro e c ⟨h1, h2, h3, h4, h5⟩
    have hcy1 : blockCycles commitLevelStartBlock = 2 := rfl
    have hcy2 : blockCycles commitLevelNextBlock = 2 := rfl
    simp only [hcy1, hcy2, instructionCycles, Execution.charge]
    exact ⟨h1, by omega, by omega, by omega, h5⟩

private theorem commit_phase2 (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 45))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hleaves : ∀ u < LENGTH,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot 0 u) 32 =
        honestLeafFn oracle.compression message salts u)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (1409264740 + (14776 + (52 + fuel))) state (fun exec calls =>
      exec.exit = .success ∧ exec.cycles = 2046789220 + (16554 + 59) ∧
      exec.oracleCalls = 83884800 + (254 + 1) ∧ calls = 83884800 + (254 + 1) ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  have hnodes : levelRangeNodes 1 16 = 16776960 := by decide
  rw [show 1409264740 + (14776 + (52 + fuel)) =
    commitLowInitBlock.length + (1 + 6 * 16 + 84 * levelRangeNodes 1 16 + (14776 + (52 + fuel))) by
    change _ = 3 + _; rw [hnodes]; omega]
  apply commitReach_linear commitLowInitBlock bm_low_init (by decide) (by decide) state hpc
    (fun i hi => by simp only [commitLowInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  let s1 := commitLowInitBlock.foldl execInstrBr state
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 48) := by
    rw [pc_foldl_linear commitLowInitBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have h1_reg : ∀ r, r ∉ [.x19, .x24, .x25] → s1.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLowInitBlock state r
      (reg_not_in_block commitLowInitBlock [.x19, .x24, .x25] (by decide) r hr)
  have h1_x19 : s1.getReg .x19 = BitVec.ofNat 64 (2 ^ (DEPTH - 1)) := by
    simp only [s1, commitLowInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx19, sh1_toNat, c_ofNat_shr LENGTH 1 (by rw [len_eq]; omega)]
    exact congrArg (BitVec.ofNat 64) (by decide)
  have h1_x24 : s1.getReg .x24 = BitVec.ofNat 64 1 := by
    simp only [s1, commitLowInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      c_se12_1, BitVec.zero_add]
  have h1_x25 : s1.getReg .x25 = BitVec.ofNat 64 CAP_START := by
    simp only [s1, commitLowInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      c_se12_17, BitVec.zero_add]; rfl
  have h1_mem : ∀ a, s1.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitLowInitBlock state a (by decide) (by simp)
  refine commitReach_mono (commit_phase2_outer oracle message salts 16 1 le_rfl (by decide) fuel s1
    h1_pc ((h1_reg .x9 (by decide)).trans hx9) h1_x19
    ((h1_reg .x21 (by decide)).trans hx21) ((h1_reg .x22 (by decide)).trans hx22)
    h1_x24 h1_x25 ((h1_reg .x26 (by decide)).trans hx26)
    (fun h' hh' v hv => by
      have hz : h' = 0 := by omega
      subst hz
      exact (readBuffer_32_congr s1 state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; have := heapSlot_lt_2len (by decide) hv; omega)
        (fun _ _ => h1_mem _)).trans (hleaves v hv))
    (fun i b hb => (maskSaltByte_eq_of_getMem_eq s1 state b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (h1_mem _)).trans (hsalts i b hb))
    (hio_hi.of_mem_outside8 (fun a _ => h1_mem a))) ?_
  intro e c ⟨h1, h2, h3, h4, h5⟩
  have hcy : blockCycles commitLowInitBlock = 3 := rfl
  rw [hnodes] at h2 h3 h4
  simp only [hcy, Execution.charge]
  exact ⟨h1, by omega, by omega, by omega, h5⟩

/-! ### Phase 1: Leaves (`i = 0..LENGTH-1`, `25..44`, `2,969,567,235` steps, `4,429,185,027` cy, `201,326,592` calls) -/

private theorem and_low53 (v : BitVec 64) :
    v &&& 0x1fffffffffffff#64 = (v <<< 11) >>> 11 := by
  have bits : ∀ j : Fin 64,(0x1fffffffffffff#64).getLsbD j.val = decide (j.val < 53) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (0x1fffffffffffff#64).getLsbD i = decide (i<53) := bits ⟨i,hi⟩
  by_cases small:i<53
  · simp only [BitVec.getLsbD_and, mask, decide_eq_true small, Bool.and_true,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, show 11+i<64 by omega,
      show ¬(11+i<11) by omega, show 11+i-11=i by omega, decide_true, decide_false,
      Bool.true_and, Bool.not_false, ↓reduceIte]
  · simp only [BitVec.getLsbD_and, mask, decide_eq_false small, Bool.and_false,
      BitVec.getLsbD_ushiftRight]
    exact (BitVec.getLsbD_of_ge (v <<< 11) (11+i) (by omega)).symm

private theorem commit_leaf_step (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (u : Nat) (hu : u < LENGTH)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx18 : state.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hxMask : state.getReg .x20 = 0x1fffffffffffff#64)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 u)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hmsg : ∀ v, u ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      state.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hleaves : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
        honestLeafFn oracle.compression message salts v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state)
    {Q : Execution → Nat → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < LENGTH then 28 else 45)) →
      s'.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 1)) →
      s'.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE →
      s'.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * (u + 1)) →
      s'.getReg .x19 = BitVec.ofNat 64 LENGTH →
      s'.getReg .x20 = 0x1fffffffffffff#64 →
      s'.getReg .x17 = BitVec.ofNat 64 (u + 1) →
      s'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s'.getReg .x22 = 17#64 →
      s'.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * (u + 1)) →
      s'.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE →
      (∀ v, u + 1 ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
        s'.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) →
      (∀ v < u + 1,
        readBuffer s' (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
          honestLeafFn oracle.compression message salts v) →
      (∀ i : Index, ∀ b < 15,
        maskSaltByte b (s'.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
          ((0#3) ++ salts i).extractLsb' (8 * b) 8) →
      ZeroIOHi s' →
      CommitReach oracle fuel s' (fun e c => Q (e.charge 264 12) (12 + c))) :
    CommitReach oracle (177 + fuel) state Q := by
  let idx : Index := ⟨u, hu⟩
  have hslot_lt : heapSlot 0 u < 2 * LENGTH := heapSlot_lt_2len (by decide) hu
  have hdst_eq : COMMIT_LEAF_BASE + 32 * u = COMMIT_TRAP_BASE + 32 * heapSlot 0 u := by
    unfold COMMIT_LEAF_BASE heapSlot DEPTH LENGTH LOG_LENGTH; omega
  let sPre := commitLeafPreBlock.foldl execInstrBr state
  let sJal := execInstrBr sPre (.JAL .x1 344#21)
  have hPre_val : ∀ (i : Nat) (hi : i < commitLeafPreBlock.length),
      memoryArgumentsValid ((commitLeafPreBlock.take i).foldl execInstrBr state) commitLeafPreBlock[i] = true := by
    have h18p : commitLeafPreBlock.all (fun ins => decide (instrDestReg ins ≠ some .x18)) = true := by decide
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [commitLeafPreBlock, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl
    · refine ⟨h18p, ?_⟩
      simp only [hx18, c_se12_0, bv64_add_zero]
      exact accessValid_8_of_aligned _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH; omega)
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    · refine ⟨h18p, ?_⟩
      simp only [hx18, c_se12_8, c_ofNat_add]
      exact accessValid_8_of_aligned _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega)
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE; rw [len_eq, mem_eq]; rw [len_eq] at hu; omega)
    all_goals exact fun _ => rfl
  have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 31) := by
    rw [pc_foldl_linear commitLeafPreBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitLeafPreBlock state a (by decide) (by simp)
  have hPre_reg : ∀ r, r ∉ [.x15, .x16] → sPre.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLeafPreBlock state r
      (reg_not_in_block commitLeafPreBlock [.x15, .x16] (by decide) r hr)
  have hPre_x15 : sPre.getReg .x15 = (salts idx).extractLsb' 0 64 := by
    simp only [sPre, commitLeafPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx18, c_se12_0, bv64_add_zero]
    exact salt_word0_eq state idx (salts idx) (hsalts idx)
  have hPre_x16 : sPre.getReg .x16 = (0#11) ++ (salts idx).extractLsb' 64 53 := by
    simp only [sPre, commitLeafPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx18, hxMask, c_se12_8, c_ofNat_add]
    rw [and_low53]
    exact salt_word1_masked_eq state idx (salts idx) (hsalts idx)
  have hPre_x17 : sPre.getReg .x17 = BitVec.ofNat 64 idx.val :=
    (hPre_reg .x17 (by decide)).trans hx17
  have hJal_pc : sJal.pc = BitVec.ofNat 64 (0x1000 + 4 * 117) := by
    simp only [sJal, execInstrBr, setPC_pc, hPre_pc]
    rw [show signExtend21 344#21 = BitVec.ofNat 64 344 by decide, c_ofNat_add]
  have hJal_x1 : sJal.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 32) := by
    simp only [sJal, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hPre_pc, pc_add_4]
  have hJal_mem : ∀ a, sJal.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPre _ a rfl).trans (hPre_mem a)
  rw [show 177 + fuel = commitLeafPreBlock.length + ((160 + (8 + (4 + (fuel + 1)))) + 1) by
    change 177 + fuel = 3 + ((160 + (8 + (4 + (fuel + 1)))) + 1); omega]
  apply commitReach_linear commitLeafPreBlock bm_leaf_pre (by decide) (by decide) state hpc hPre_val
  apply commitReach_single (.JAL .x1 344#21) (by decide) dm_leaf_jal (by simp) sPre hPre_pc rfl
  obtain ⟨sR, hR_post, hR_run⟩ := sub_leaf_hash_oracle CommitGolf.Artifact.commitCode
    (decode 8 CommitGolf.Artifact.commitData) 117 commit_has_leaf_subroutine (by decide) sJal hJal_pc
    (COMMIT_MSG_BASE + 256 * u) (by unfold COMMIT_MSG_BASE; omega)
    (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (fun w hw k hk => msg_word_ne_io hu hw hk)
    (message idx) (fun w hw => (hJal_mem _).trans (hmsg u le_rfl hu w hw))
    (salts idx) idx
    ((getReg_execInstrBr_of_ne sPre _ .x8 (by decide)).trans ((hPre_reg .x8 (by decide)).trans hx8))
    ((getReg_execInstrBr_of_ne sPre _ .x15 (by decide)).trans hPre_x15)
    ((getReg_execInstrBr_of_ne sPre _ .x16 (by decide)).trans hPre_x16)
    ((getReg_execInstrBr_of_ne sPre _ .x17 (by decide)).trans hPre_x17)
    ((getReg_execInstrBr_of_ne sPre _ .x21 (by decide)).trans ((hPre_reg .x21 (by decide)).trans hx21))
    ((getReg_execInstrBr_of_ne sPre _ .x22 (by decide)).trans ((hPre_reg .x22 (by decide)).trans hx22))
    (hio_hi.of_mem_outside8 (fun a _ => hJal_mem a)) oracle
  apply commitReach_of_oracle_step (hR_run _ true)
  have hR_pc : sR.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by
    rw [hR_post.1, hJal_x1, c_mask4 _ (by decide) (by decide)]
  have hR_reg : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29] →
      sR.getReg r = state.getReg r := fun r hr =>
    (hR_post.2.2.2 r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))).trans
      ((getReg_execInstrBr_of_ne sPre _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; apply hr; subst hm; simp)).trans
        (hPre_reg r (fun hm => hr (mem_subset_of_all _ _ (by decide) hm))))
  have hLeafEq : leafDigest oracle.compression (salts idx) idx (message idx) =
      honestLeafFn oracle.compression message salts u := by
    unfold honestLeafFn; simp only [hu, ↓reduceDIte]; rfl
  have hcp := copy4Block_spec .x23 (Or.inl rfl) sR (COMMIT_LEAF_BASE + 32 * u)
    (honestLeafFn oracle.compression message salts u)
    ((hR_reg .x21 (by decide)).trans hx21) ((hR_reg .x23 (by decide)).trans hx23)
    (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq]; omega)
    (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE; rw [len_eq, mem_eq]; rw [len_eq] at hu; omega)
    (fun j hj k hk => by rw [hdst_eq]; exact heap_word_ne_io hslot_lt hj (by omega))
    (fun k hk => by rw [hR_post.2.1 k hk, hLeafEq])
  let sCp := (copy4Block .x23).foldl execInstrBr sR
  let sAdv := commitLeafAdvBlock.foldl execInstrBr sCp
  let sEnd := execInstrBr sAdv (.BLTU .x17 .x19 0x1fc0#13)
  apply commitReach_linear (copy4Block .x23) bm_leaf_copy (by decide) (by decide) sR hR_pc hcp.1
  have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 40) := by
    rw [pc_foldl_linear (copy4Block .x23) sR (by decide), hR_pc, ← BitVec.ofNat_add]; rfl
  apply commitReach_linear commitLeafAdvBlock bm_leaf_adv (by decide) (by decide) sCp hCp_pc
    (fun i hi => by simp only [commitLeafAdvBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  have hAdv_pc : sAdv.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by
    rw [pc_foldl_linear commitLeafAdvBlock sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
  apply commitReach_single (.BLTU .x17 .x19 0x1fc0#13) (by decide) dm_leaf_bltu (by simp) sAdv hAdv_pc rfl
  have hAdv_reg : ∀ r, r ∉ [.x8, .x18, .x17, .x23] → sAdv.getReg r = sCp.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLeafAdvBlock sCp r
      (reg_not_in_block commitLeafAdvBlock [.x8, .x18, .x17, .x23] (by decide) r hr)
  have hAdv_x8 : sAdv.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u + 1)) := by
    have hCp8 : sCp.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u) :=
      (hcp.2.2.2 .x8 (by decide)).trans ((hR_reg .x8 (by decide)).trans hx8)
    simp only [sAdv, commitLeafAdvBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp8, c_se12_256, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hAdv_x18 : sAdv.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * (u + 1)) := by
    have hCp18 : sCp.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u) :=
      (hcp.2.2.2 .x18 (by decide)).trans ((hR_reg .x18 (by decide)).trans hx18)
    simp only [sAdv, commitLeafAdvBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp18, c_se12_16, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hAdv_x23 : sAdv.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * (u + 1)) := by
    have hCp23 : sCp.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u) :=
      (hcp.2.2.2 .x23 (by decide)).trans ((hR_reg .x23 (by decide)).trans hx23)
    simp only [sAdv, commitLeafAdvBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp23, c_se12_32, c_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hAdv_x17 : sAdv.getReg .x17 = BitVec.ofNat 64 (u + 1) := by
    have hCp17 : sCp.getReg .x17 = BitVec.ofNat 64 u :=
      (hcp.2.2.2 .x17 (by decide)).trans ((hR_reg .x17 (by decide)).trans hx17)
    simp only [sAdv, commitLeafAdvBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hCp17, c_se12_1, c_ofNat_add]
  have hAdv_x19 : sAdv.getReg .x19 = BitVec.ofNat 64 LENGTH :=
    (hAdv_reg .x19 (by decide)).trans ((hcp.2.2.2 .x19 (by decide)).trans ((hR_reg .x19 (by decide)).trans hx19))
  have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (if u + 1 < LENGTH then 28 else 45)) := by
    simp only [sEnd, execInstrBr, hAdv_x17, hAdv_x19, hAdv_pc]
    by_cases hlt : u + 1 < LENGTH
    · have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 LENGTH) = true :=
        c_ult_of_lt (by unfold LENGTH LOG_LENGTH at *; omega) (by unfold LENGTH LOG_LENGTH; omega) hlt
      simp only [hlt, hult, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x1fc0#13 = BitVec.ofNat 64 (2 ^ 64 - 64) by decide, c_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    · have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 LENGTH) = false :=
        c_ult_of_ge (by unfold LENGTH LOG_LENGTH at *; omega) (by unfold LENGTH LOG_LENGTH; omega) (by omega)
      simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
  have hEnd_mem : ∀ a, sEnd.getMem a = sCp.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sAdv _ a rfl).trans
      (foldl_execInstrBr_getMem_outside_sd .x21 [] commitLeafAdvBlock sCp a (by decide) (by simp))
  have hEnd_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (COMMIT_TRAP_BASE + 32 * heapSlot 0 u + 8 * j)) →
      (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sEnd.getMem a = state.getMem a := fun a hdst hio =>
    (hEnd_mem a).trans ((hcp.2.2.1 a (by intro j hj; rw [hdst_eq]; exact hdst j hj)).trans
      ((hR_post.2.2.1 a hio).trans (hJal_mem a)))
  have hpres : ∀ r, r ∈ ([.x9, .x19, .x21, .x22, .x26] : List Reg) → sEnd.getReg r = state.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (getReg_execInstrBr_of_ne sAdv _ .x9 (by decide)).trans ((hAdv_reg .x9 (by decide)).trans ((hcp.2.2.2 .x9 (by decide)).trans (hR_reg .x9 (by decide))))
    · exact (getReg_execInstrBr_of_ne sAdv _ .x19 (by decide)).trans ((hAdv_reg .x19 (by decide)).trans ((hcp.2.2.2 .x19 (by decide)).trans (hR_reg .x19 (by decide))))
    · exact (getReg_execInstrBr_of_ne sAdv _ .x21 (by decide)).trans ((hAdv_reg .x21 (by decide)).trans ((hcp.2.2.2 .x21 (by decide)).trans (hR_reg .x21 (by decide))))
    · exact (getReg_execInstrBr_of_ne sAdv _ .x22 (by decide)).trans ((hAdv_reg .x22 (by decide)).trans ((hcp.2.2.2 .x22 (by decide)).trans (hR_reg .x22 (by decide))))
    · exact (getReg_execInstrBr_of_ne sAdv _ .x26 (by decide)).trans ((hAdv_reg .x26 (by decide)).trans ((hcp.2.2.2 .x26 (by decide)).trans (hR_reg .x26 (by decide))))
  refine commitReach_mono (hcont sEnd hEnd_pc
    ((getReg_execInstrBr_of_ne sAdv _ .x8 (by decide)).trans hAdv_x8)
    ((hpres .x9 (by decide)).trans hx9)
    ((getReg_execInstrBr_of_ne sAdv _ .x18 (by decide)).trans hAdv_x18)
    ((hpres .x19 (by decide)).trans hx19)
    ((getReg_execInstrBr_of_ne sAdv _ .x20 (by decide)).trans
      ((hAdv_reg .x20 (by decide)).trans ((hcp.2.2.2 .x20 (by decide)).trans
        ((hR_reg .x20 (by decide)).trans hxMask))))
    ((getReg_execInstrBr_of_ne sAdv _ .x17 (by decide)).trans hAdv_x17)
    ((hpres .x21 (by decide)).trans hx21)
    ((hpres .x22 (by decide)).trans hx22)
    ((getReg_execInstrBr_of_ne sAdv _ .x23 (by decide)).trans hAdv_x23)
    ((hpres .x26 (by decide)).trans hx26)
    (fun v hv1 hv2 w hw => (hEnd_mem_out _ (fun k hk => msg_word_ne_heap_word hv2 hw hslot_lt hk)
      (fun k hk => msg_word_ne_io hv2 hw hk)).trans (hmsg v (by omega) hv2 w hw))
    (fun v hv => by
      by_cases hvu : v = u
      · subst hvu
        rw [← hdst_eq]
        exact (readBuffer_32_congr sEnd sCp _ (by unfold COMMIT_LEAF_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun _ _ => hEnd_mem _)).trans hcp.2.1
      · have hne := heapSlot_ne_same (h := 0) hvu
        have hsl := heapSlot_lt_2len (by decide) (show v < 2 ^ (DEPTH - 0) by change v < 16777216; have := len_eq; omega)
        exact (readBuffer_32_congr sEnd state _ (by unfold COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
          (fun j hj => hEnd_mem_out _ (fun k hk => heap_word_ne_heap_word hsl hslot_lt hj hk hne)
            (fun k hk => heap_word_ne_io hsl hj hk))).trans (hleaves v (by omega)))
    (fun i b hb => by
      have ha_lt : COMMIT_SALT_BASE + 16 * i.val + b < 2 ^ 64 := by
        have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega
      exact (maskSaltByte_eq_of_getMem_eq sEnd state b _ ha_lt
        (hEnd_mem_out _ (fun k hk => salt_dw_ne_heap_word hb hslot_lt hk)
          (fun k hk => salt_dw_ne_io hb hk))).trans (hsalts i b hb))
    (fun k hk1 hk2 => (hEnd_mem_out _ (fun j hj => io_hi_ne_heap_word hslot_lt hj hk1 hk2)
      (fun j hj => io_hi_ne_io_lo hj hk1 hk2)).trans (hio_hi k hk1 hk2))) ?_
  intro e c hq
  have hcy0 : blockCycles commitLeafPreBlock = 3 := rfl
  have hcy1 : blockCycles (copy4Block .x23) = 8 := rfl
  have hcy2 : blockCycles commitLeafAdvBlock = 4 := rfl
  simp only [charge_charge, hcy0, hcy1, hcy2, instructionCycles] at hq ⊢
  exact hq

private theorem commit_leaf_loop (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (rem u : Nat) (hrem : 1 ≤ rem) (hsum : u + rem = LENGTH)
    (fuel : Nat) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx18 : state.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hxMask : state.getReg .x20 = 0x1fffffffffffff#64)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 u)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hmsg : ∀ v, u ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      state.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hleaves : ∀ v < u,
      readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot 0 v) 32 =
        honestLeafFn oracle.compression message salts v)
    (hsalts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (state.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ salts i).extractLsb' (8 * b) 8)
    (hio_hi : ZeroIOHi state) :
    CommitReach oracle (177 * rem + (1409264740 + (14776 + (52 + fuel)))) state (fun exec calls =>
      exec.exit = .success ∧
      exec.cycles = 264 * rem + (2046789220 + (16554 + 59)) ∧
      exec.oracleCalls = 12 * rem + (83884800 + (254 + 1)) ∧
      calls = 12 * rem + (83884800 + (254 + 1)) ∧
      HonestCommitted oracle.compression message salts exec.state) := by
  induction rem generalizing u state with
  | zero => omega
  | succ rem' ih =>
    rw [show 177 * (rem' + 1) + (1409264740 + (14776 + (52 + fuel))) =
      177 + (177 * rem' + (1409264740 + (14776 + (52 + fuel)))) by omega]
    apply commit_leaf_step oracle message salts u (by omega) _ state
      hpc hx8 hx9 hx18 hx19 hxMask hx17 hx21 hx22 hx23 hx26 hmsg hleaves hsalts hio_hi
    intro s' hpc' hx8' hx9' hx18' hx19' hxMask' hx17' hx21' hx22' hx23' hx26' hmsg' hl' hs' hio'
    cases rem' with
    | zero =>
      have hnot : ¬ (u + 1 < LENGTH) := by omega
      simp only [hnot, ↓reduceIte] at hpc'
      simp only [Nat.mul_zero, Nat.zero_add]
      refine commitReach_mono (commit_phase2 oracle message salts fuel s' hpc' hx9' hx19' hx21' hx22' hx26'
        (fun v hv => hl' v (by omega)) hs' hio') ?_
      intro e c ⟨h1, h2, h3, h4, h5⟩
      simp only [Execution.charge]
      exact ⟨h1, by omega, by omega, by omega, h5⟩
    | succ rem'' =>
      have hlt : u + 1 < LENGTH := by omega
      simp only [hlt, ↓reduceIte] at hpc'
      refine commitReach_mono (ih (u + 1) (by omega) (by omega) s'
        hpc' hx8' hx9' hx18' hx19' hxMask' hx17' hx21' hx22' hx23' hx26' hmsg' hl' hs' hio') ?_
      intro e c ⟨h1, h2, h3, h4, h5⟩
      simp only [Execution.charge]
      exact ⟨h1, by omega, by omega, by omega, h5⟩

/-! ### Prologue, Single `RANDOM` Syscall, and Top-Level `commit_run_exists` -/

private theorem execute_random_ecall (image : Image) (steps : Nat) (state : MachineState)
    (hfetch : fetch image state = some (.base .ECALL))
    (hx5 : state.getReg .x5 = 2#64)
    (hval : randomArgumentsValid state = true)
    (bytes : Nat) (hbytes : (state.getReg .x11).toNat = bytes) :
    execute image (steps + 1) state true = (do
      let answer ← liftM ($ᵗ BitVec (8 * bytes) : ProbComp (BitVec (8 * bytes)))
      let result ← execute image steps (writeBits state (state.getReg .x10) answer) true
      pure (result.charge (1 + (bytes + 7) / 8) 0)) := by
  subst hbytes
  have h20 : ¬ ((2#64 : Word) = 0) := by decide
  have h21 : ¬ ((2#64 : Word) = 1) := by decide
  have h22 : (true && decide ((2#64 : Word) = 2) && true) = true := by decide
  simp only [execute, hfetch, hx5, hval, h20, h21, h22, ↓reduceIte]

private theorem commit_prologue_spec (message : Message) :
    ∃ sPro : MachineState,
      submission.run .commit message =
        (execute (submission.image .commit) (6999999975 + 1) sPro true >>=
          fun result => pure (result.charge 24 0)) ∧
      sPro.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) ∧
      sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE ∧
      sPro.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE ∧
      sPro.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      sPro.getReg .x19 = BitVec.ofNat 64 LENGTH ∧
      sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x23 = BitVec.ofNat 64 COMMIT_LEAF_BASE ∧
      sPro.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      sPro.getReg .x22 = 17#64 ∧
      sPro.getReg .x5 = 2#64 ∧
      sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x11 = BitVec.ofNat 64 COMMIT_SALT_BYTES ∧
      (∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
        sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w) ∧
      ZeroIOHi sPro ∧
      randomArgumentsValid sPro = true ∧
      fetch (submission.image .commit) sPro = some (.base .ECALL) ∧
      (sPro.getReg .x11).toNat = COMMIT_SALT_BYTES := by
  let s0 := submission.initialState .commit message
  let sPro := commitPrologueBlock.foldl execInstrBr s0
  have h0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := by
    simp only [s0, Submission.initialState, Riscv.initialMachine, MachineState.pc_setReg]; rfl
  have h0_x10 : s0.getReg .x10 = BitVec.ofNat 64 COMMIT_MSG_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have h0_x11 : s0.getReg .x11 = BitVec.ofNat 64 COMMIT_ROOT_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have h0_x12 : s0.getReg .x12 = BitVec.ofNat 64 COMMIT_TRAP_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hPro_pc : sPro.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by
    rw [pc_foldl_linear commitPrologueBlock s0 (by decide), h0_pc, ← BitVec.ofNat_add]; rfl
  have hPro_mem : ∀ a, sPro.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] commitPrologueBlock s0 a (by decide) (by simp)
  have hPro_regs :
      sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE ∧
      sPro.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE ∧
      sPro.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE ∧
      sPro.getReg .x19 = BitVec.ofNat 64 LENGTH ∧
      sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x23 = BitVec.ofNat 64 COMMIT_LEAF_BASE ∧
      sPro.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      sPro.getReg .x22 = 17#64 ∧
      sPro.getReg .x5 = 2#64 ∧
      sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE ∧
      sPro.getReg .x11 = BitVec.ofNat 64 COMMIT_SALT_BYTES := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sPro, commitPrologueBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      h0_x10, h0_x11, h0_x12]
    all_goals decide
  have hRand_val : randomArgumentsValid sPro = true := by
    unfold randomArgumentsValid rangeValid
    rw [hPro_regs.2.2.2.2.2.2.2.2.2.1, hPro_regs.2.2.2.2.2.2.2.2.2.2]
    decide
  have hRand_fetch : fetch (submission.image .commit) sPro = some (.base .ECALL) :=
    commit_fetch sPro 24 (.base .ECALL) (by decide) hPro_pc (by rw [packed_get_eq_getDiv]; exact dm_rand_ecall)
  have hRand_bytes : (sPro.getReg .x11).toNat = COMMIT_SALT_BYTES := by
    rw [hPro_regs.2.2.2.2.2.2.2.2.2.2]; decide
  have himg : submission.image .commit =
      ⟨decode 32 CommitGolf.Artifact.commitCode, decode 8 CommitGolf.Artifact.commitData⟩ := rfl
  have hsteps : submission.steps .commit = commitPrologueBlock.length + (6999999975 + 1) := by
    change 7000000000 = 24 + (6999999975 + 1); omega
  have hcy : blockCycles commitPrologueBlock = 24 := rfl
  have hrun : submission.run .commit message =
      (execute (submission.image .commit) (6999999975 + 1) sPro true >>=
        fun result => pure (result.charge 24 0)) := by
    have hrun0 : submission.run .commit message =
        execute (submission.image .commit) (submission.steps .commit) s0 true := by
      simp only [Submission.run, show (Program.commit != Program.check) = true from rfl, ↓reduceIte, s0]
    rw [hrun0, hsteps, himg]
    rw [execute_linear_block CommitGolf.Artifact.commitCode _ 0 commitPrologueBlock bm_prologue (by decide)
      (by decide) s0 h0_pc (fun i hi => by
        simp only [commitPrologueBlock, List.length_cons, List.length_nil] at hi
        interval_cases i <;> rfl)]
    rw [← himg, hcy]
  exact ⟨sPro, hrun, hPro_pc, hPro_regs.1, hPro_regs.2.1, hPro_regs.2.2.1,
    hPro_regs.2.2.2.1, hPro_regs.2.2.2.2.1, hPro_regs.2.2.2.2.2.1,
    hPro_regs.2.2.2.2.2.2.1, hPro_regs.2.2.2.2.2.2.2.1, hPro_regs.2.2.2.2.2.2.2.2.1,
    hPro_regs.2.2.2.2.2.2.2.2.2.1, hPro_regs.2.2.2.2.2.2.2.2.2.2,
    fun v hv w hw => (hPro_mem _).trans (initial_commit_msg_word message v hv w hw),
    (initial_commit_zeroIOHi message).of_mem_outside8 (fun a _ => hPro_mem a),
    hRand_val, hRand_fetch, hRand_bytes⟩

private theorem commit_suffix_spec (oracle : Oracle) (message : Message) (sPro : MachineState)
    (hPro_pc : sPro.pc = BitVec.ofNat 64 (0x1000 + 4 * 24))
    (hx8 : sPro.getReg .x8 = BitVec.ofNat 64 COMMIT_MSG_BASE)
    (hx26 : sPro.getReg .x26 = BitVec.ofNat 64 COMMIT_ROOT_BASE)
    (hx9 : sPro.getReg .x9 = BitVec.ofNat 64 COMMIT_TRAP_BASE)
    (hx19 : sPro.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx18 : sPro.getReg .x18 = BitVec.ofNat 64 COMMIT_SALT_BASE)
    (hx23 : sPro.getReg .x23 = BitVec.ofNat 64 COMMIT_LEAF_BASE)
    (hx21 : sPro.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : sPro.getReg .x22 = 17#64)
    (hx10 : sPro.getReg .x10 = BitVec.ofNat 64 COMMIT_SALT_BASE)
    (hmsg0 : ∀ v, ∀ hv : v < LENGTH, ∀ w < 32,
      sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w)
    (hio0 : ZeroIOHi sPro)
    (raw : BitVec (8 * COMMIT_SALT_BYTES)) :
    CommitReach oracle 6999999975 (writeBits sPro (sPro.getReg .x10) raw) (fun exec calls =>
      exec.exit = .success ∧
      exec.cycles = 6475990860 ∧
      exec.oracleCalls = 285211647 ∧
      calls = 285211647 ∧
      HonestCommitted oracle.compression message (extractSalts raw) exec.state) := by
  let sR := writeBits sPro (sPro.getReg .x10) raw
  have hR_pc : sR.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
    rw [writeBits_pc, hPro_pc, pc_add_4]
  have hR_reg : ∀ r, sR.getReg r = sPro.getReg r := fun r => writeBits_register sPro _ raw r
  have hR_msg : ∀ v, 0 ≤ v → ∀ hv : v < LENGTH, ∀ w < 32,
      sR.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) = wordOfEntry (message ⟨v, hv⟩) w := by
    intro v _ hv w hw
    have hout : sR.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) =
        sPro.getMem (BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * v + 8 * w)) := by
      refine writeBits_memory_outside sPro (sPro.getReg .x10) _ raw ?_
      rw [hx10]
      intro j hj
      have hlen : (8 * COMMIT_SALT_BYTES + 7) / 8 = COMMIT_SALT_BYTES := by decide
      rw [hlen] at hj
      rw [c_ofNat_add, alignToDword_ofNat _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega)]
      exact bv64_ne_of_lt (by unfold COMMIT_MSG_BASE LENGTH LOG_LENGTH at *; omega)
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega)
        (by unfold COMMIT_MSG_BASE COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
    exact hout.trans (hmsg0 v hv w hw)
  have hR_io : ZeroIOHi sR := by
    intro k hk1 hk2
    have hout : sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) =
        sPro.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) := by
      refine writeBits_memory_outside sPro (sPro.getReg .x10) _ raw ?_
      rw [hx10]
      intro j hj
      have hlen : (8 * COMMIT_SALT_BYTES + 7) / 8 = COMMIT_SALT_BYTES := by decide
      rw [hlen] at hj
      rw [c_ofNat_add, alignToDword_ofNat _ (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega)]
      exact bv64_ne_of_lt (by unfold SCRATCH_IO; omega)
        (by unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega)
        (by unfold SCRATCH_IO COMMIT_SALT_BASE COMMIT_TRAP_BASE COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega)
    exact hout.trans (hio0 k hk1 hk2)
  have hR_salts : ∀ i : Index, ∀ b < 15,
      maskSaltByte b (sR.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
        ((0#3) ++ extractSalts raw i).extractLsb' (8 * b) 8 := by
    intro i b hb
    have hi := i.isLt
    have hwb := write_bits_byte sPro (BitVec.ofNat 64 COMMIT_SALT_BASE) raw (16 * i.val + b)
      (by unfold COMMIT_SALT_BYTES LENGTH LOG_LENGTH at *; omega) (by decide)
    have haddr : BitVec.ofNat 64 COMMIT_SALT_BASE + BitVec.ofNat 64 (16 * i.val + b) =
        BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b) := by
      rw [c_ofNat_add, Nat.add_assoc]
    rw [haddr] at hwb
    change maskSaltByte b ((writeBits sPro (sPro.getReg .x10) raw).getByte _) = _
    rw [hx10, hwb]
    by_cases h14 : b < 14
    · simp only [maskSaltByte, h14, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      simp only [extractSalts, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hbit,
        decide_true, Bool.true_and, show 8 * b + bit < 117 by omega, ↓reduceIte,
        show 128 * i.val + (8 * b + bit) = 8 * (16 * i.val + b) + bit by omega]
    · have hb14 : b = 14 := by omega
      subst hb14
      simp only [maskSaltByte, show ¬ (14 < 14) by decide, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      by_cases h5 : bit < 5
      · have h31 : (31#8).getLsbD bit = true := by interval_cases bit <;> decide
        simp only [extractSalts, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_true, decide_true, Bool.true_and, show 8 * 14 + bit < 117 by omega, ↓reduceIte,
          show 128 * i.val + (8 * 14 + bit) = 8 * (16 * i.val + 14) + bit by omega]
      · have h31 : (31#8).getLsbD bit = false := by interval_cases bit <;> decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
          hbit, h31, Bool.and_false, decide_true, Bool.true_and, show ¬ (8 * 14 + bit < 117) by omega, ↓reduceIte]
        simp
  rw [show (6999999975 : Nat) = commitLeafInitBlock.length +
      (177 * LENGTH + (1409264740 + (14776 + (52 + 2621153172)))) by decide]
  apply commitReach_linear commitLeafInitBlock bm_leaf_init (by decide) (by decide) sR hR_pc
    (fun i hi => by simp only [commitLeafInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
  let sL0 := commitLeafInitBlock.foldl execInstrBr sR
  have hL0_pc : sL0.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
    rw [pc_foldl_linear commitLeafInitBlock sR (by decide), hR_pc, ← BitVec.ofNat_add]; rfl
  have hL0_x17 : sL0.getReg .x17 = BitVec.ofNat 64 0 := by
    simp only [sL0, commitLeafInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, c_se12_0, BitVec.zero_add] <;> rfl
  have hL0_mask : sL0.getReg .x20 = 0x1fffffffffffff#64 := by
    simp only [sL0, commitLeafInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0,
      reduceCtorEq, ↓reduceIte, BitVec.zero_add] <;> rfl
  have hL0_reg : ∀ r, r ∉ [.x20,.x17] → sL0.getReg r = sR.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved commitLeafInitBlock sR r
      (reg_not_in_block commitLeafInitBlock [.x20,.x17] (by decide) r hr)
  have hL0_mem : ∀ a, sL0.getMem a = sR.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] commitLeafInitBlock sR a (by decide) (by simp)
  refine commitReach_mono (commit_leaf_loop oracle message (extractSalts raw) LENGTH 0 (by decide) (by omega)
    2621153172 sL0 hL0_pc
    (by rw [hL0_reg .x8 (by decide), hR_reg, hx8]; rfl)
    (by rw [hL0_reg .x9 (by decide), hR_reg, hx9])
    (by rw [hL0_reg .x18 (by decide), hR_reg, hx18]; rfl)
    (by rw [hL0_reg .x19 (by decide), hR_reg, hx19])
    hL0_mask hL0_x17
    (by rw [hL0_reg .x21 (by decide), hR_reg, hx21])
    (by rw [hL0_reg .x22 (by decide), hR_reg, hx22])
    (by rw [hL0_reg .x23 (by decide), hR_reg, hx23]; rfl)
    (by rw [hL0_reg .x26 (by decide), hR_reg, hx26])
    (fun v hv1 hv2 w hw => (hL0_mem _).trans (hR_msg v hv1 hv2 w hw))
    (fun _ hv => absurd hv (Nat.not_lt_zero _))
    (fun i b hb => (maskSaltByte_eq_of_getMem_eq sL0 sR b _ (by have := i.isLt; unfold COMMIT_SALT_BASE COMMIT_TRAP_BASE LENGTH LOG_LENGTH at *; omega)
      (hL0_mem _)).trans (hR_salts i b hb))
    (hR_io.of_mem_outside8 (fun a _ => hL0_mem a))) ?_
  intro e c ⟨h1, h2, h3, h4, h5⟩
  have hcy : blockCycles commitLeafInitBlock = 3 := rfl
  simp only [hcy, Execution.charge]
  have hL : LENGTH = 16777216 := rfl
  rw [hL] at h2 h3 h4
  rw [h2, h3, h4]
  exact ⟨h1, rfl, rfl, rfl, h5⟩

/-- Complete fixed-oracle execution theorem for `submission.run .commit message`:
for every fixed oracle and message, `oracle.run (submission.run .commit message)` equals
a deterministic function `execFn` mapped over the single 256 MiB uniform `RANDOM` sample,
with exact exit `.success`, exact cycles `6,509,545,317`, exact oracle calls `285,211,647`,
and `HonestCommitted` for `extractSalts raw`. -/
theorem commit_run_exists (oracle : Oracle) (message : Message) :
    ∃ execFn : BitVec (8 * COMMIT_SALT_BYTES) → Execution,
      oracle.run (submission.run .commit message) =
        (fun raw => (execFn raw, 285211647)) <$> ($ᵗ BitVec (8 * COMMIT_SALT_BYTES)) ∧
      ∀ raw,
        (execFn raw).exit = .success ∧
        (execFn raw).cycles = 6509545317 ∧
        (execFn raw).oracleCalls = 285211647 ∧
        HonestCommitted oracle.compression message (extractSalts raw) (execFn raw).state := by
  obtain ⟨sPro, hPro_run, hPro_pc, hx8, hx26, hx9, hx19, hx18, hx23, hx21, hx22, hx5, hx10, _hx11,
    hmsg0, hio0, hRand_val, hRand_fetch, hRand_bytes⟩ := commit_prologue_spec message
  have hsuffix : ∀ raw : BitVec (8 * COMMIT_SALT_BYTES),
      ∃ e : Execution,
        oracle.run (execute (submission.image .commit) 6999999975 (writeBits sPro (sPro.getReg .x10) raw) true) =
          pure (e, 285211647) ∧
        e.exit = .success ∧ e.cycles = 6475990860 ∧ e.oracleCalls = 285211647 ∧
        HonestCommitted oracle.compression message (extractSalts raw) e.state := by
    intro raw
    obtain ⟨e, c, hrun, h1, h2, h3, h4, h5⟩ := commit_suffix_spec oracle message sPro
      hPro_pc hx8 hx26 hx9 hx19 hx18 hx23 hx21 hx22 hx10 hmsg0 hio0 raw
    subst h4
    exact ⟨e, hrun, h1, h2, h3, h5⟩
  choose baseExec hbase_spec using hsuffix
  refine ⟨fun raw => (baseExec raw).charge 33554457 0, ?_, fun raw => ?_⟩
  · have hrb : 1 + (COMMIT_SALT_BYTES + 7) / 8 = 33554433 := by
      unfold COMMIT_SALT_BYTES LENGTH LOG_LENGTH; omega
    rw [hPro_run, execute_random_ecall _ 6999999975 sPro hRand_fetch hx5 hRand_val COMMIT_SALT_BYTES hRand_bytes, hrb]
    simp only [bind_assoc, pure_bind, oracle_run_coins_bind, map_eq_bind_pure_comp, Function.comp_def]
    apply bind_congr; intro raw
    have hfun : (fun x : Execution => pure ((x.charge 33554433 0).charge 24 0)) =
        (fun x : Execution => pure (x.charge 33554457 0) : Execution → OracleComp World Execution) := by
      funext x; rw [charge_charge]
    rw [hfun, oracle_run_bind_pure_charge, (hbase_spec raw).1, map_pure]
  · obtain ⟨_, h1, h2, h3, h5⟩ := hbase_spec raw
    dsimp only [Execution.charge]
    rw [h2, h3]
    exact ⟨h1, rfl, rfl, h5⟩

end CommitGolfCandidate
