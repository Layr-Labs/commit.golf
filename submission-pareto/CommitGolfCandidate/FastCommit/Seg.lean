import CommitGolfCandidate.CommitProof

/-! Lane A, fast S1U1 commit image: exact straight-line segments (`CommitSeg`) and shared
predicates/constants. Owner: A0 (lead). Fully proved, no `sorry`.

`CommitSeg oracle steps cy calls s s'` says: for every fixed oracle, running `steps` machine steps
from `s` lands deterministically in `s'`, charging exactly `cy` cycles and `calls` oracle calls,
whatever the rest of the run does. Segments compose with `CommitSeg.trans`; a segment in front of a
`CommitReach` goal is consumed with `CommitSeg.reach`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

/-! ### Constants of the S1U1 image -/

/-- Commit image length in instruction words. -/
def FC_LEN : Nat := 780
/-- `x22` during the whole commit: `17 <<< 37`; `remu w, w, x22` computes `reduce17Words` on word 3. -/
def FC_K : Nat := 17 * 2 ^ 37
/-- `x19` during the leaf phase: the 53-bit salt mask `2^53 - 1`. -/
def FC_MASK53 : Nat := 2 ^ 53 - 1

/-- Program counter of instruction word `w`. -/
abbrev fcPC (w : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * w)

/-! ### Shared predicates -/

/-- The compression ABI registers, set once after RANDOM (words 11..13) and never written again. -/
def FastABI (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0

/-- Bytes `0..6` of a word are zero (only the top byte may be nonzero). -/
def Low56Zero (w : Word64) : Prop := w.extractLsb' 0 56 = 0#56

/-- Bytes `base+32 .. base+62` are zero: words `base+32/40/48` are zero and word `base+56` has
only its top byte possibly nonzero. With `sb tag, 63(base)` in front, the 64 bytes at `base` are
`hardenInput (readBuffer base 32) tag`. Holds for `H = SCRATCH_IO` throughout the commit and for
heap slot `j+1` while node `j` of a hardened level is being hashed in place. -/
def ZeroUpper (s : MachineState) (base : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (base + 32)) = 0 ∧
  s.getMem (BitVec.ofNat 64 (base + 40)) = 0 ∧
  s.getMem (BitVec.ofNat 64 (base + 48)) = 0 ∧
  Low56Zero (s.getMem (BitVec.ofNat 64 (base + 56)))


/-! ### Phase predicates -/

/-- Salt bytes `0..13` and the low 5 bits of byte 14 of every 16-byte salt slot hold `salts`. -/
def SaltsOK (s : MachineState) (salts : Index → Salt) : Prop :=
  ∀ i : Index, ∀ b < 15,
    maskSaltByte b (s.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salts i).extractLsb' (8 * b) 8

/-- Tag registers of the leaf phase: `x1..x4, x6, x7, x9 = 1..7` (absorb tags) and
`x14..x17 = 32..35` (leaf harden tags). -/
def LeafTagRegs (s : MachineState) : Prop :=
  s.getReg .x1 = BitVec.ofNat 64 1 ∧ s.getReg .x2 = BitVec.ofNat 64 2 ∧
  s.getReg .x3 = BitVec.ofNat 64 3 ∧ s.getReg .x4 = BitVec.ofNat 64 4 ∧
  s.getReg .x6 = BitVec.ofNat 64 5 ∧ s.getReg .x7 = BitVec.ofNat 64 6 ∧
  s.getReg .x9 = BitVec.ofNat 64 7 ∧
  s.getReg .x14 = BitVec.ofNat 64 32 ∧ s.getReg .x15 = BitVec.ofNat 64 33 ∧
  s.getReg .x16 = BitVec.ofNat 64 34 ∧ s.getReg .x17 = BitVec.ofNat 64 35

/-- `x24` during the leaf phase: the loop end value of `x8`, `2^32 + COMMIT_MSG_BASE - 32`. -/
def FC_END : Nat := 2 ^ 32 + COMMIT_MSG_BASE - 32

/-- First word of leaf copy `i` of the unrolled leaf loop (design G): copies `0..3` at
`230 + 68 i`, the mid-group `addi x8, x8, 1024` at word 502, copies `4..7` at `231 + 68 i`;
`fcLB 8 = 775` is the group tail. -/
def fcLB (i : Nat) : Nat := 230 + 68 * i + (if 4 ≤ i then 1 else 0)

/-- Register file at the top of a leaf group starting at leaf `u` (word 230). -/
def LeafRegs (s : MachineState) (u : Nat) : Prop :=
  FastABI s ∧
  s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u - 32) ∧
  s.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u) ∧
  s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u) ∧
  s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
  s.getReg .x22 = BitVec.ofNat 64 FC_K ∧
  s.getReg .x19 = BitVec.ofNat 64 FC_MASK53 ∧
  s.getReg .x20 = BitVec.ofNat 64 u ∧
  s.getReg .x24 = BitVec.ofNat 64 FC_END ∧
  LeafTagRegs s

/-- Register file at the top of leaf `u` when it is copy `i` of the unrolled leaf loop (word
`fcLB i`, `i ≤ 8`): `x8 = G - 32 (+ 1024 from copy 4 on)` for the group's first entry
`G = COMMIT_MSG_BASE + 256 (u - i)`; `x18`, `x23` still point at the group's first leaf `u - i`. -/
def LeafRegsAt (s : MachineState) (u i : Nat) : Prop :=
  FastABI s ∧
  s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * (u - i) + 1024 * (if 4 ≤ i then 1 else 0) - 32) ∧
  s.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u - 16 * i) ∧
  s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u - 32 * i) ∧
  s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
  s.getReg .x22 = BitVec.ofNat 64 FC_K ∧
  s.getReg .x19 = BitVec.ofNat 64 FC_MASK53 ∧
  s.getReg .x20 = BitVec.ofNat 64 u ∧
  s.getReg .x24 = BitVec.ofNat 64 FC_END ∧
  LeafTagRegs s

/-! ### Exact segments -/

def CommitSeg (oracle : Oracle) (steps cy calls : Nat) (s s' : MachineState) : Prop :=
  ∀ fuel, oracle.run (execute (submission.image .commit) (steps + fuel) s true) =
    (fun r => (r.1.charge cy calls, calls + r.2)) <$>
      oracle.run (execute (submission.image .commit) fuel s' true)

theorem CommitSeg.refl (oracle : Oracle) (s : MachineState) : CommitSeg oracle 0 0 0 s s := by
  intro fuel
  rw [Nat.zero_add]
  have hid : (fun r : Execution × Nat => (r.1.charge 0 0, 0 + r.2)) = id := by
    funext r; rcases r with ⟨e, c⟩; cases e; simp [Execution.charge]
  rw [hid, id_map]

theorem CommitSeg.trans {oracle : Oracle} {n1 c1 k1 n2 c2 k2 : Nat} {s s1 s2 : MachineState}
    (h1 : CommitSeg oracle n1 c1 k1 s s1) (h2 : CommitSeg oracle n2 c2 k2 s1 s2) :
    CommitSeg oracle (n1 + n2) (c1 + c2) (k1 + k2) s s2 := by
  intro fuel
  rw [Nat.add_assoc, h1 (n2 + fuel), h2 fuel, Functor.map_map]
  congr 1
  funext r
  rw [charge_charge]
  congr 1
  · congr 1 <;> omega
  · omega

/-- Restate a segment with equal counts (to normalize arithmetic). -/
theorem CommitSeg.cast {oracle : Oracle} {n c k n' c' k' : Nat} {s s' : MachineState}
    (h : CommitSeg oracle n c k s s') (hn : n = n') (hc : c = c') (hk : k = k') :
    CommitSeg oracle n' c' k' s s' := by
  subst hn hc hk; exact h

theorem CommitSeg.reach {oracle : Oracle} {n c k fuel : Nat} {s s' : MachineState}
    {Q : Execution → Nat → Prop} (h : CommitSeg oracle n c k s s')
    (hnext : CommitReach oracle fuel s' (fun e m => Q (e.charge c k) (k + m))) :
    CommitReach oracle (n + fuel) s Q :=
  commitReach_of_oracle_step (h fuel) hnext

/-- A matched straight-line block of linear instructions is a segment with no oracle calls. -/
theorem CommitSeg.linear (oracle : Oracle) {base : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.commitCode base blk)
    (hlin : blk.all isLinearInstr = true)
    (hbd : 0x1000 + 4 * (base + blk.length) < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr s) blk[i] = true) :
    CommitSeg oracle blk.length (blockCycles blk) 0 s (blk.foldl execInstrBr s) := by
  intro fuel
  change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
    decode 8 CommitGolf.Artifact.commitData⟩ (blk.length + fuel) s true) = _
  rw [execute_linear_block CommitGolf.Artifact.commitCode _ base blk hmatch hlin hbd s hpc hval,
      oracle_run_bind_pure_charge]
  change (fun r => (r.1.charge (blockCycles blk) 0, r.2)) <$>
    oracle.run (execute (submission.image .commit) fuel (blk.foldl execInstrBr s) true) = _
  congr 1
  funext r
  rw [Nat.zero_add]

/-- One non-ECALL base instruction (also branches and jumps) is a segment of one step. -/
theorem CommitSeg.single (oracle : Oracle) {idx : Nat} (ins : Instr) (hi : idx < 780)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx, hi⟩) = some (.base ins))
    (hnoE : ins ≠ .ECALL ∧ ins ≠ .EBREAK ∧ (∀ c r, ins ≠ .CSRS c r) ∧
      (∀ r w, ins ≠ .LI r w) ∧ (∀ r s, ins ≠ .MV r s) ∧ ins ≠ .NOP)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hmem : memoryArgumentsValid s ins = true) :
    CommitSeg oracle 1 (instructionCycles (.base ins)) 0 s (execInstrBr s ins) := by
  intro fuel
  change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
    decode 8 CommitGolf.Artifact.commitData⟩ (1 + fuel) s true) = _
  rw [Nat.add_comm 1 fuel,
      execute_single_base CommitGolf.Artifact.commitCode _ idx ins hi hdec hnoE (by omega) s hpc hmem,
      oracle_run_bind_pure_charge]
  change (fun r => (r.1.charge (instructionCycles (.base ins)) 0, r.2)) <$>
    oracle.run (execute (submission.image .commit) fuel (execInstrBr s ins) true) = _
  congr 1
  funext r
  rw [Nat.zero_add]

/-- One compression ECALL at word `idx` with `a0 = src`, `a2 = dst`: one step, 8 cycles, 1 call.
The result state advances `pc` by 4, keeps every register, writes `wordOf256 d j` at `dst + 8j`
(`j < 4`, `d = compression (readBuffer s src 64)`) and keeps every other memory word. -/
theorem CommitSeg.compress (oracle : Oracle) {idx : Nat} (hi : idx < 780)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx, hi⟩) = some (.base .ECALL))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (habi : FastABI s) (src dst : Nat)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 src) (hx12 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hsrc_al : src % 8 = 0) (hsrc_rg : src + 64 ≤ MEMORY_BYTES)
    (hdst_al : dst % 8 = 0) (hdst_rg : dst + 32 ≤ MEMORY_BYTES) :
    ∃ s', CommitSeg oracle 1 8 1 s s' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (dst + 8 * j)) =
        wordOf256 (oracle.compression (readBuffer s src 64)) j) ∧
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dst + 8 * j)) → s'.getMem addr = s.getMem addr) := by
  obtain ⟨ht0, hlen, hkind⟩ := habi
  have hmem : MEMORY_BYTES = 68719476736 := rfl
  have hsrcN : (s.getReg .x10).toNat = src := by
    rw [hx10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdstN : (s.getReg .x12).toNat = dst := by
    rw [hx12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let d := oracle.compression (readBuffer s src 64)
  have hw := writeBits_256_getMem s dst hdst_al (by omega) d
  refine ⟨writeBits s (BitVec.ofNat 64 dst) d, ?_, ?_, ?_, hw.1, hw.2⟩
  · intro fuel
    change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
      decode 8 CommitGolf.Artifact.commitData⟩ (1 + fuel) s true) = _
    rw [Nat.add_comm 1 fuel,
      execute_compress_ecall_packed CommitGolf.Artifact.commitCode _ idx hi hdec (by omega) s hpc
        ht0 hkind hlen (by rw [hsrcN]; exact hsrc_al) (by rw [hdstN]; exact hdst_al)
        (by rw [hsrcN]; exact hsrc_rg) (by rw [hdstN]; exact hdst_rg) fuel true,
      hsrcN, hx12, oracle_run_compQ_bind, oracle_run_bind_pure_charge, Functor.map_map]
    rfl
  · rw [writeBits_pc, hpc, pc_add_4]; congr 1
  · intro r; exact writeBits_register s _ d r

/-- A matched linear block whose every instruction has valid memory arguments, as an existential
segment (convenient when the final state is only used through its properties). -/
theorem CommitSeg.linear' (oracle : Oracle) {base : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.commitCode base blk)
    (hlin : blk.all isLinearInstr = true)
    (hbd : 0x1000 + 4 * (base + blk.length) < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr s) blk[i] = true) :
    ∃ s', CommitSeg oracle blk.length (blockCycles blk) 0 s s' ∧
      s' = blk.foldl execInstrBr s ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + blk.length)) :=
  ⟨_, CommitSeg.linear oracle blk hmatch hlin hbd s hpc hval, rfl, by
    rw [pc_foldl_linear blk s hlin, hpc, ← BitVec.ofNat_add]; congr 1; omega⟩

end CommitGolfCandidate
