import CommitGolfCandidate.SubroutineProofs
import CommitGolfCandidate.InputMemory
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.CountingCoins
import CommitGolfCandidate.Probability

/-! Public interface of the `commit` proof (fast S1U1 commit image, lane A).

This file holds only what the rest of the certificate needs from the commit side:
address constants, salt extraction, `maskSaltByte`, `HonestCommitted`, `commit_salts_uniform`
and the `CommitReach` combinators. `OpeningProof` imports this file only, so editing the
machine-level commit proof (`CommitGolfCandidate/FastCommit/*`) never rebuilds `OpeningProof`.
The top-level theorem `commit_run_exists` lives in `CommitGolfCandidate.FastCommit.Main`. -/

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
`specRoot`, every binary heap slot `heapSlot h u` (`0 ≤ h ≤ 16`) holds `treeNode`, every 4-ary cap
heap slot `heapSlot (16 + 2*l) u` (`0 ≤ l < 4`) holds `cap4Node`, and every salt slot holds the
14 raw low bytes plus the 5 high bits (masked in byte 14) of `salts i`. -/
def HonestCommitted (compress : Compression) (perm : Perm) (message : Message) (salts : Index → Salt)
    (state : MachineState) : Prop :=
  readBuffer state COMMIT_ROOT_BASE 32 = specRoot compress perm message salts ∧
  (∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h),
    readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 =
      treeNode compress (honestLeafFn compress perm message salts) h u) ∧
  (∀ l < 4, ∀ u < 2 ^ (8 - 2 * l),
    readBuffer state (COMMIT_TRAP_BASE + 32 * heapSlot (CAP_START + 2 * l) u) 32 =
      cap4Node perm (treeNode compress (honestLeafFn compress perm message salts) CAP_START) l u) ∧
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

theorem commitReach_mono {oracle : Oracle} {steps : Nat} {state : MachineState}
    {P Q : Execution → Nat → Prop} (h : CommitReach oracle steps state P)
    (himp : ∀ e c, P e c → Q e c) : CommitReach oracle steps state Q := by
  obtain ⟨e, c, hrun, hp⟩ := h
  exact ⟨e, c, hrun, himp e c hp⟩

theorem commitReach_of_oracle_step {oracle : Oracle} {stepCost fuel cy ocalls : Nat}
    {state s' : MachineState} {Q : Execution → Nat → Prop}
    (hstep : oracle.run (execute (submission.image .commit) (stepCost + fuel) state true) =
      (fun r => (r.1.charge cy ocalls, ocalls + r.2)) <$>
        oracle.run (execute (submission.image .commit) fuel s' true))
    (hnext : CommitReach oracle fuel s' (fun e c => Q (e.charge cy ocalls) (ocalls + c))) :
    CommitReach oracle (stepCost + fuel) state Q := by
  obtain ⟨e, c, hrun, hq⟩ := hnext
  refine ⟨e.charge cy ocalls, ocalls + c, ?_, hq⟩
  rw [hstep, hrun, map_pure]

theorem commitReach_linear {oracle : Oracle} {base fuel : Nat} (blk : List Instr)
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

theorem commitReach_single {oracle : Oracle} {idx fuel : Nat} (ins : Instr)
    (hi : idx < 298)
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

end CommitGolfCandidate
