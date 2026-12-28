import CommitGolfCandidate.CommitProof

/-! Design Beta-Clean 298-word commit image: exact straight-line segments (`CommitSeg`) and shared
predicates/constants. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

/-! ### Constants of the 298-word Commit Image -/

def FC_LEN : Nat := 298
def FC_K21 : Nat := 21 * 2 ^ 35
def FC_K67 : Nat := 67 * 2 ^ 35
def FC_K47 : Nat := 47 * 2 ^ 35
def FC_MASK53 : Nat := 2 ^ 53 - 1
def FC_END : Nat := COMMIT_MSG_BASE + 2 ^ 32

/-- Program counter of instruction word `w`. -/
abbrev fcPC (w : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * w)

/-! ### Shared Predicates -/

/-- Compression ABI (`x5 = 0, x11 = 64, x13 = 0`). -/
def FastABI (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0

/-- Forward permutation ABI (`x5 = 0, x11 = 200, x13 = 1`). -/
def PermABI (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧ s.getReg .x11 = 200 ∧ s.getReg .x13 = 1

/-- Bytes `0..6` of a word are zero (only the top byte may be nonzero). -/
def Low56Zero (w : Word64) : Prop := w.extractLsb' 0 56 = 0#56

/-- Bytes `base+32 .. base+62` are zero: words `base+32/40/48` are zero and word `base+56` has
only its top byte possibly nonzero. -/
def ZeroUpper (s : MachineState) (base : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (base + 32)) = 0 ∧
  s.getMem (BitVec.ofNat 64 (base + 40)) = 0 ∧
  s.getMem (BitVec.ofNat 64 (base + 48)) = 0 ∧
  Low56Zero (s.getMem (BitVec.ofNat 64 (base + 56)))

/-- Salt bytes `0..13` and the low 5 bits of byte 14 of every 16-byte salt slot hold `salts`. -/
def SaltsOK (s : MachineState) (salts : Index → Salt) : Prop :=
  ∀ i : Index, ∀ b < 15,
    maskSaltByte b (s.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + b))) =
      ((0#3) ++ salts i).extractLsb' (8 * b) 8

/-- Constant registers preserved throughout the entire leaf loop. -/
def LeafConstRegs (s : MachineState) : Prop :=
  s.getReg .x5 = 0 ∧
  s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
  s.getReg .x22 = BitVec.ofNat 64 FC_K21 ∧
  s.getReg .x19 = BitVec.ofNat 64 FC_MASK53 ∧
  s.getReg .x24 = BitVec.ofNat 64 FC_END ∧
  s.getReg .x1 = 1#64 ∧ s.getReg .x2 = 200#64 ∧ s.getReg .x3 = 64#64 ∧
  s.getReg .x14 = 0x20#64 ∧ s.getReg .x15 = 0x21#64 ∧
  s.getReg .x16 = 0x22#64 ∧ s.getReg .x17 = 0x23#64 ∧
  s.getReg .x25 = 0x24#64 ∧ s.getReg .x26 = 0x25#64 ∧
  s.getReg .x27 = 0x26#64 ∧ s.getReg .x28 = 0x27#64

/-- Register file at the top of leaf iteration `u` (word 45). -/
def LeafRegs (s : MachineState) (u : Nat) : Prop :=
  LeafConstRegs s ∧
  s.getReg .x8 = BitVec.ofNat 64 (COMMIT_MSG_BASE + 256 * u) ∧
  s.getReg .x18 = BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * u) ∧
  s.getReg .x23 = BitVec.ofNat 64 (COMMIT_LEAF_BASE + 32 * u) ∧
  s.getReg .x20 = BitVec.ofNat 64 u

/-! ### Exact Straight-Line Execution Segments (`CommitSeg`) -/

def CommitSeg (oracle : Oracle) (steps cy calls : Nat) (s s' : MachineState) : Prop :=
  ∀ fuel,
    oracle.run (execute (submission.image .commit) (steps + fuel) s true) =
      (fun r => (r.1.charge cy calls, calls + r.2)) <$>
        oracle.run (execute (submission.image .commit) fuel s' true)

theorem CommitSeg.refl (oracle : Oracle) (s : MachineState) : CommitSeg oracle 0 0 0 s s := by
  intro fuel
  rw [Nat.zero_add]
  have h : (fun r : Execution × Nat => (r.1.charge 0 0, 0 + r.2)) = id := by
    funext ⟨e, c⟩; cases e; simp [Execution.charge]
  rw [h, id_map]

theorem CommitSeg.trans {oracle : Oracle} {st1 cy1 oc1 st2 cy2 oc2 : Nat} {s0 s1 s2 : MachineState}
    (h1 : CommitSeg oracle st1 cy1 oc1 s0 s1) (h2 : CommitSeg oracle st2 cy2 oc2 s1 s2) :
    CommitSeg oracle (st1 + st2) (cy1 + cy2) (oc1 + oc2) s0 s2 := by
  intro fuel
  rw [Nat.add_assoc, h1 (st2 + fuel), h2 fuel, Functor.map_map]
  congr 1; funext ⟨e, c⟩; simp only [charge_charge]
  apply Prod.ext
  · rw [Nat.add_comm cy2 cy1, Nat.add_comm oc2 oc1]
  · omega

theorem CommitSeg.cast {oracle : Oracle} {st1 st2 cy1 cy2 oc1 oc2 : Nat} {s s' : MachineState}
    (h : CommitSeg oracle st1 cy1 oc1 s s') (hst : st1 = st2) (hcy : cy1 = cy2) (hoc : oc1 = oc2) :
    CommitSeg oracle st2 cy2 oc2 s s' := by
  subst hst; subst hcy; subst hoc; exact h

theorem CommitSeg.reach {oracle : Oracle} {steps cy calls fuel : Nat} {s s' : MachineState}
    {Q : Execution → Nat → Prop} (h : CommitSeg oracle steps cy calls s s')
    (hnext : CommitReach oracle fuel s' (fun e c => Q (e.charge cy calls) (calls + c))) :
    CommitReach oracle (steps + fuel) s Q :=
  commitReach_of_oracle_step (h fuel) hnext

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
  congr 1; funext r; rw [Nat.zero_add]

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

theorem CommitSeg.single (oracle : Oracle) {idx : Nat} (ins : Instr) (hi : idx < 298)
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
  congr 1; funext r; rw [Nat.zero_add]

theorem CommitSeg.compress (oracle : Oracle) {idx : Nat} (hi : idx < 298)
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

theorem CommitSeg.permute (oracle : Oracle) {idx : Nat} (hi : idx < 298)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨idx, hi⟩) = some (.base .ECALL))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (habi : PermABI s) (src dst : Nat)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 src) (hx12 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hsrc_al : src % 8 = 0) (hsrc_rg : src + 200 ≤ MEMORY_BYTES)
    (hdst_al : dst % 8 = 0) (hdst_rg : dst + 200 ≤ MEMORY_BYTES) :
    ∃ s', CommitSeg oracle 1 8 1 s s' ∧
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ j < 25, s'.getMem (BitVec.ofNat 64 (dst + 8 * j)) =
        wordOf1600 (oracle.permutation (readBuffer s src 200)) j) ∧
      (∀ addr, (∀ j < 25, addr ≠ BitVec.ofNat 64 (dst + 8 * j)) → s'.getMem addr = s.getMem addr) := by
  obtain ⟨ht0, hlen, hkind⟩ := habi
  have hmem : MEMORY_BYTES = 68719476736 := rfl
  have hsrcN : (s.getReg .x10).toNat = src := by
    rw [hx10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdstN : (s.getReg .x12).toNat = dst := by
    rw [hx12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let st := oracle.permutation (readBuffer s src 200)
  have hw := writeBits_1600_getMem s dst hdst_al (by omega) st
  refine ⟨writeBits s (BitVec.ofNat 64 dst) st, ?_, ?_, ?_, hw.1, hw.2⟩
  · intro fuel
    change oracle.run (execute ⟨decode 32 CommitGolf.Artifact.commitCode,
      decode 8 CommitGolf.Artifact.commitData⟩ (1 + fuel) s true) = _
    rw [Nat.add_comm 1 fuel,
      execute_perm_ecall_packed CommitGolf.Artifact.commitCode _ idx hi hdec (by omega) s hpc
        ht0 hkind hlen (by rw [hsrcN]; exact hsrc_al) (by rw [hdstN]; exact hdst_al)
        (by rw [hsrcN]; exact hsrc_rg) (by rw [hdstN]; exact hdst_rg) fuel true,
      hsrcN, hx12]
    exact (oracle_run_permQ_bind oracle (readBuffer s src 200) _).trans (by rw [oracle_run_bind_pure_charge, Functor.map_map]; rfl)
  · rw [writeBits_pc, hpc, pc_add_4]; congr 1
  · intro r; exact writeBits_register s _ st r

end CommitGolfCandidate
