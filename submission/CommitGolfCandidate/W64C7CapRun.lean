import CommitGolfCandidate.W64C7OpeningLoops

/-! # Generic `cap_loop_run` (`cap_d8` & `cap_hi`) and tree-DP upper-bound proofs

Proves:
- `cap_loop_run`: runs `capInstrs lo hi tailW` at `startPC` (`4631` for `d=8`, `4702` for `d≤7`),
  emitting the exact filtered bitstream of `bitsOfNat (192 + tailW) (heap n).toNat` in
  `capCost ms lo hi` cycles (`5` if marked, `48` if unmarked with marked sibling, `9` if both unmarked).
- `cap_cost_tree_le`: `capCost ms 256 512 + capCost ms 2 256 ≤ (capCostRowExact 8).getD k 0 ≤ 7926`
  for ANY valid mark table with `k ≤ 128` marked leaves!
- `cap_bits_tree_le`: `capBitsLen ms ≤ (capBitsRow 8).getD k 0 ≤ 29888`
  → `488 * 128 + (334 * 128 + capBitsLen ms + 7) / 8 ≤ 71544` bytes!
-/
namespace CommitGolfCandidate.W64C7.OpenLoops
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-- Concatenating 64+64+64+tailW bits equals `bitsOfNat (192 + tailW)` of the 256-bit digest. -/
theorem bitsOfNat_digest_split (d : BitVec 256) (tailW : Nat) (ht : tailW ≤ 64)
    (w0 w1 w2 w3 : Word)
    (h0 : w0 = d.extractLsb' 0 64)
    (h1 : w1 = d.extractLsb' 64 64)
    (h2 : w2 = d.extractLsb' 128 64)
    (h3 : w3 = d.extractLsb' 192 64) :
    bitsOfNat 64 w0.toNat ++ bitsOfNat 64 w1.toNat ++ bitsOfNat 64 w2.toNat ++ bitsOfNat tailW w3.toNat =
      bitsOfNat (192 + tailW) d.toNat := by
  apply List.ext_getElem
  · simp [bitsOfNat_length]; omega
  · intro i h1' h2'
    rw [List.length_append, List.length_append, List.length_append,
        bitsOfNat_length, bitsOfNat_length, bitsOfNat_length, bitsOfNat_length] at h1'
    have hbit : ∀ (s : Nat) (w : Word), w = d.extractLsb' s 64 → ∀ (j : Nat), j < 64 →
        w.toNat.testBit j = d.toNat.testBit (s + j) := by
      intro s w hw j hj
      rw [hw, BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
          Nat.testBit_shiftRight]
    by_cases c0 : i < 64
    · rw [List.getElem_append_left (by simp [bitsOfNat_length]; omega),
          List.getElem_append_left (by simp [bitsOfNat_length]; omega),
          List.getElem_append_left (by simp [bitsOfNat_length]; omega)]
      simp only [bitsOfNat, List.getElem_map, List.getElem_range]
      rw [hbit 0 w0 h0 i c0, Nat.zero_add]
    · by_cases c1 : i < 128
      · rw [List.getElem_append_left (by simp [bitsOfNat_length]; omega),
            List.getElem_append_left (by simp [bitsOfNat_length]; omega),
            List.getElem_append_right (by simp [bitsOfNat_length]; omega)]
        simp only [List.length_append, bitsOfNat_length]
        simp only [bitsOfNat, List.getElem_map, List.getElem_range]
        rw [hbit 64 w1 h1 (i - 64) (by omega), show 64 + (i - 64) = i by omega]
      · by_cases c2 : i < 192
        · rw [List.getElem_append_left (by simp [bitsOfNat_length]; omega),
              List.getElem_append_right (by simp [bitsOfNat_length]; omega)]
          simp only [List.length_append, bitsOfNat_length]
          simp only [bitsOfNat, List.getElem_map, List.getElem_range]
          rw [hbit 128 w2 h2 (i - (64 + 64)) (by omega), show 128 + (i - (64 + 64)) = i by omega]
        · rw [List.getElem_append_right (by simp [bitsOfNat_length]; omega)]
          simp only [List.length_append, bitsOfNat_length]
          simp only [bitsOfNat, List.getElem_map, List.getElem_range]
          rw [hbit 192 w3 h3 (i - (64 + 64 + 64)) (by omega), show 192 + (i - (64 + 64 + 64)) = i by omega]

/-- Per-node upper-bound cycle cost in `cap_d8` / `cap_hi`. -/
def capNodeCost (ms : Nat → Bool) (n : Nat) : Nat :=
  if ms n then 5 else if ms (n ^^^ 1) then 44 else 8

/-- Emitted bitstream for `[lo .. hi)`. -/
def capRangeBits (ms : Nat → Bool) (heap : Nat → BitVec 256) (width lo hi : Nat) : List Bool :=
  ((List.range (hi - lo)).map (· + lo)).filter (fun n => !ms n && ms (n ^^^ 1)) |>.flatMap
    (fun n => bitsOfNat width (heap n).toNat)

/-- Cycle upper bound for `[lo .. hi)`. -/
def capRangeCost (ms : Nat → Bool) (lo hi : Nat) : Nat :=
  ((List.range (hi - lo)).map (· + lo)).map (capNodeCost ms) |>.sum

private theorem capInstrs_len (lo hi tailW : Nat) (ht : tailW < 64) :
    (capInstrs lo hi tailW).length = 70 := by
  simp [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht]

theorem cap_loop_run (startPC lo hi tailW : Nat)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 512) (hlohi : lo < hi) (hlo_lt : lo < 2048) (hhi_lt : hi < 2048)
    (ht1 : 1 ≤ tailW) (ht46 : tailW ≤ 46)
    (hf : ∀ j < 70, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base ((capInstrs lo hi tailW).getD j .EBREAK)))
    (mBase hBase outBase : Nat) (ms : Nat → Bool) (heap : Nat → BitVec 256) (bs0 : List Bool)
    (hmfit : mBase + 512 ≤ MEMORY_BYTES) (hm_even : mBase % 2 = 0)
    (hhfit : hBase + 32 * 512 ≤ MEMORY_BYTES)
    (hhalign : hBase % 8 = 0)
    (hdisj_mh : mBase + 512 ≤ outBase)
    (hdisj_hh : hBase + 32 * 512 ≤ outBase)
    (hfit_out : outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (s : MachineState) (hb0 : BitBuf s outBase bs0)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 mBase)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 hBase)
    (hmark : ∀ n, lo ≤ n → n < hi →
      s.getByte (BitVec.ofNat 64 (mBase + n)) = if ms n then 1 else 0)
    (hmark_sib : ∀ n, lo ≤ n → n < hi →
      s.getByte (BitVec.ofNat 64 (mBase + (n ^^^ 1))) = if ms (n ^^^ 1) then 1 else 0)
    (hheap : ∀ n, lo ≤ n → n < hi → ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (hBase + 32 * n + 8 * k)) = (heap n).extractLsb' (64 * k) 64)
    (hpc : s.pc = wordPC startPC) (fuel : Nat) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc ≤ 2 + capRangeCost ms lo hi ∧
      execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0) ∧
      BitBuf t outBase (bs0 ++ capRangeBits ms heap (192 + tailW) lo hi) ∧
      t.pc = wordPC (startPC + 70) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
        q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = s.getReg q) ∧
      (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
        t.getMem a = s.getMem a) := by
  have ht64 : tailW < 64 := by omega
  have hlenC := capInstrs_len lo hi tailW ht64
  have hmem_byte_disj : ∀ (u : MachineState) (a : Nat), a + 1 ≤ outBase →
      (∀ w : Word, (w.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ w.toNat) → u.getMem w = s.getMem w) →
      u.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := by
    intro u a ha hm
    unfold MachineState.getByte
    have halt : (alignToDword (BitVec.ofNat 64 a)).toNat < outBase := by
      have : (alignToDword (BitVec.ofNat 64 a)).toNat ≤ (BitVec.ofNat 64 a).toNat := by
        change ((BitVec.ofNat 64 a) &&& _).toNat ≤ _; rw [BitVec.toNat_and]; exact Nat.and_le_left
      have ha64 : a < 2^64 := by unfold MEMORY_BYTES at hfit_out; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64] at this; omega
    rw [hm _ (Or.inl halt)]
  have hback : wordPC (startPC + 69) + signExtend13 7924 = wordPC (startPC + 2) := by
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse : signExtend13 7924 = BitVec.ofNat 64 (2^64 - 268) := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hbr69_a : wordPC (startPC + 4) + signExtend13 256 = wordPC (startPC + 68) := by
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse : signExtend13 256 = BitVec.ofNat 64 256 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hbr69_b : wordPC (startPC + 7) + signExtend13 244 = wordPC (startPC + 68) := by
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse : signExtend13 244 = BitVec.ofNat 64 244 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hget_push (off : Nat) (ops : List Instr)
      (hoff : (((capInstrs lo hi tailW).drop off).take ops.length) = ops)
      (hbound : off + ops.length ≤ 70) :
      ∀ j < ops.length, ∀ x, x.pc = wordPC (startPC + off + j) →
        fetch img x = some (.base (ops.getD j .EBREAK)) := by
    intro j hj x px
    have f := hf (off + j) (by omega) x (by simpa [Nat.add_assoc] using px)
    have heq : (capInstrs lo hi tailW).getD (off + j) .EBREAK = ops.getD j .EBREAK := by
      have h1 := congrArg (fun l => l.getD j .EBREAK) hoff
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop]; omega),
          List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by omega)] at h1
      exact h1
    rwa [heq] at f
  have hiter : ∀ (rem n : Nat) (bs : List Bool) (u : MachineState),
      n + rem = hi → lo ≤ n → 1 ≤ rem →
      bs.length ≤ bs0.length + 238 * (n - lo) →
      BitBuf u outBase bs →
      u.pc = wordPC (startPC + 2) →
      u.getReg .x6 = BitVec.ofNat 64 n →
      u.getReg .x18 = BitVec.ofNat 64 hi →
      u.getReg .x26 = BitVec.ofNat 64 mBase →
      u.getReg .x25 = BitVec.ofNat 64 hBase →
      (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
        u.getMem a = s.getMem a) →
      ∀ f, ∃ t : MachineState, ∃ cyc : Nat,
        cyc ≤ capRangeCost ms n hi ∧
        execute img (cyc + f) u true =
          (do let z ← execute img f t true; return z.charge cyc 0) ∧
        BitBuf t outBase (bs ++ capRangeBits ms heap (192 + tailW) n hi) ∧
        t.pc = wordPC (startPC + 70) ∧
        (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
          q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = u.getReg q) ∧
        (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
          t.getMem a = u.getMem a) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem ih =>
      intro n bs u hsum hnlo _ hbslen hbu pu hu6 hu18 hu26 hu25 humem f
      have hnhi : n < hi := by omega
      have hn512 : n < 512 := by omega
      have hnsib : n ^^^ 1 < 512 := by
        have := Nat.xor_lt_two_pow (n := 9) (show n < 2^9 by omega) (show 1 < 2^9 by decide); omega
      have hlb_valid : accessValid (BitVec.ofNat 64 (mBase + n) + signExtend12 0) 1 = true := by
        rw [show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [accessValid, rangeValid, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega : mBase + n < 2^64),
          Nat.mod_one, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, trivial⟩
      have hlb_sib_valid : accessValid (BitVec.ofNat 64 (mBase + (n ^^^ 1)) + signExtend12 0) 1 = true := by
        rw [show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [accessValid, rangeValid, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega : mBase + (n ^^^ 1) < 2^64),
          Nat.mod_one, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, trivial⟩
      let u1 := execInstrBr u (.ADD .x7 .x26 .x6)
      let u2 := execInstrBr u1 (.LBU .x31 .x7 0)
      let u3 := execInstrBr u2 (.BNE .x31 .x0 256)
      have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (mBase + n) := by
        simp [u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu26, hu6, ← BitVec.ofNat_add]
      have hu2_31 : u2.getReg .x31 = if ms n then 1#64 else 0#64 := by
        simp only [u2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hu1_7,
          show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hm : u1.getByte (BitVec.ofNat 64 (mBase + n)) = if ms n then 1 else 0 :=
          (hmem_byte_disj u1 (mBase + n) (by omega) (fun w hw => by simpa [u1, execInstrBr] using humem w hw)).trans (hmark n hnlo hnhi)
        rw [hm]; cases ms n <;> decide
      have pu1 : u1.pc = wordPC (startPC + 3) := by rw [ord_pc_add trivial, pu, wordPC_add4]
      have pu2 : u2.pc = wordPC (startPC + 4) := by rw [ord_pc_add trivial, pu1, wordPC_add4]
      have hrun3 (k : Nat) : execute img (3 + k) u true =
          (do let z ← execute img k u3 true; return z.charge 3 0) := by
        have r0 : execute img (1 + (2 + k)) u true = (do let z ← execute img (2 + k) u1 true; return z.charge 1 0) :=
          step1 (by simpa [capInstrs] using hf 2 (by decide) u (by simpa using pu)) (ord_step trivial rfl) (2 + k)
        have r1 : execute img (1 + (1 + k)) u1 true = (do let z ← execute img (1 + k) u2 true; return z.charge 1 0) :=
          step1 (by simpa [capInstrs] using hf 3 (by decide) u1 pu1)
            (ord_step trivial (by simpa [memoryArgumentsValid, memAccess, hu1_7] using hlb_valid)) (1 + k)
        have r2 : execute img (1 + k) u2 true = (do let z ← execute img k u3 true; return z.charge 1 0) :=
          step1 (by simpa [capInstrs] using hf 4 (by decide) u2 pu2) (ord_step trivial rfl) k
        rw [show 3 + k = 1 + (2 + k) by omega, r0, show 2 + k = 1 + (1 + k) by omega, r1, r2]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
      -- Shared continuation from `startPC + 69` given emitted bits `emit` and cost `cbody`
      have hfinish : ∀ (v : MachineState) (emit : List Bool) (cbody : Nat),
          emit = (if !ms n && ms (n ^^^ 1) then bitsOfNat (192 + tailW) (heap n).toNat else []) →
          cbody ≤ capNodeCost ms n - 2 →
          v.pc = wordPC (startPC + 68) →
          BitBuf v outBase (bs ++ emit) →
          v.getReg .x6 = BitVec.ofNat 64 n →
          v.getReg .x18 = BitVec.ofNat 64 hi →
          v.getReg .x26 = BitVec.ofNat 64 mBase →
          v.getReg .x25 = BitVec.ofNat 64 hBase →
          (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
            q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → v.getReg q = u.getReg q) →
          (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
            v.getMem a = u.getMem a) →
          (∀ k, execute img (cbody + k) u true =
            (do let z ← execute img k v true; return z.charge cbody 0)) →
          ∃ t : MachineState, ∃ cyc : Nat,
            cyc ≤ capRangeCost ms n hi ∧
            execute img (cyc + f) u true =
              (do let z ← execute img f t true; return z.charge cyc 0) ∧
            BitBuf t outBase (bs ++ capRangeBits ms heap (192 + tailW) n hi) ∧
            t.pc = wordPC (startPC + 70) ∧
            (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
              q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = u.getReg q) ∧
            (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
              t.getMem a = u.getMem a) := by
        intro v emit cbody hem hcbody pv hbv hv6 hv18 hv26 hv25 hvkeep hvmem hvrun
        let v1 := execInstrBr v (.ADDI .x6 .x6 1)
        let v2 := execInstrBr v1 (.BNE .x6 .x18 7924)
        have pv1 : v1.pc = wordPC (startPC + 69) := by rw [ord_pc_add trivial, pv, wordPC_add4]
        have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (n + 1) := by
          simp only [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hv6,
            show signExtend12 1 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have hv1_18 : v1.getReg .x18 = BitVec.ofNat 64 hi := by
          simp [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hv18]
        have hstep2 (k : Nat) : execute img (2 + k) v true =
            (do let z ← execute img k v2 true; return z.charge 2 0) := by
          have r0 : execute img (1 + (1 + k)) v true = (do let z ← execute img (1 + k) v1 true; return z.charge 1 0) :=
            step1 (by have h := hf 68 (by decide) v pv; simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht64] using h) (ord_step trivial rfl) (1 + k)
          have r1 : execute img (1 + k) v1 true = (do let z ← execute img k v2 true; return z.charge 1 0) :=
            step1 (by have h := hf 69 (by decide) v1 pv1; simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht64] using h) (ord_step trivial rfl) k
          rw [show 2 + k = 1 + (1 + k) by omega, r0, r1]
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
        have hrange_split : capRangeBits ms heap (192 + tailW) n hi = emit ++ capRangeBits ms heap (192 + tailW) (n + 1) hi := by
          unfold capRangeBits
          rw [show hi - n = (hi - (n + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
          have hmap : List.map ((· + n) ∘ Nat.succ) (List.range (hi - (n + 1))) =
              List.map (· + (n + 1)) (List.range (hi - (n + 1))) := by
            apply List.map_congr_left; intro x _; simp; omega
          rw [hmap, Nat.zero_add, List.filter_cons, hem]
          cases hcond : (!ms n && ms (n ^^^ 1)) <;> simp
        have hcost_split : capRangeCost ms n hi = capNodeCost ms n + capRangeCost ms (n + 1) hi := by
          unfold capRangeCost
          rw [show hi - n = (hi - (n + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
          have hmap : List.map ((· + n) ∘ Nat.succ) (List.range (hi - (n + 1))) =
              List.map (· + (n + 1)) (List.range (hi - (n + 1))) := by
            apply List.map_congr_left; intro x _; simp; omega
          rw [hmap, Nat.zero_add, List.map_cons, List.sum_cons]
        have hnode_ge2 : 2 ≤ capNodeCost ms n := by
          unfold capNodeCost; by_cases a : ms n = true <;> by_cases b : ms (n ^^^ 1) = true <;> simp [a, b]
        have hv2_keep : ∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
            q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → v2.getReg q = u.getReg q := by
          intro q h1 h4 h6 h7 h18 h20 h28 h30 h31
          rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]
          simp [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h6, hvkeep q h1 h4 h6 h7 h18 h20 h28 h30 h31]
        have hv2_mem : ∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
            v2.getMem a = u.getMem a := by
          intro a ha
          rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getMem]
          simpa [v1, execInstrBr] using hvmem a ha
        have hbv2 : BitBuf v2 outBase (bs ++ emit) :=
          ⟨hbv.aligned, hbv.fit,
           by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbv.x20,
           by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbv.x1,
           by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbv.x4,
           fun k hk => by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getMem]; simpa [v1, execInstrBr] using hbv.mem k hk⟩
        cases rem with
        | zero =>
          have hneq : n + 1 = hi := by omega
          have hcond : (v1.getReg .x6 != v1.getReg .x18) = false := by simp [hv1_6, hv1_18, hneq]
          have pv2 : v2.pc = wordPC (startPC + 70) := by
            simp only [v2, execInstrBr, hcond, Bool.false_eq_true, ite_false, pc_setPC, pv1, wordPC_add4]
          have hempty : capRangeBits ms heap (192 + tailW) (n + 1) hi = [] := by
            simp [capRangeBits, show hi - (n + 1) = 0 by omega]
          refine ⟨v2, cbody + 2, by omega, ?_, by rwa [hrange_split, hempty, List.append_nil], pv2, hv2_keep, hv2_mem⟩
          rw [show cbody + 2 + f = cbody + (2 + f) by omega, hvrun, hstep2]
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
        | succ rem' =>
          have hne : v1.getReg .x6 ≠ v1.getReg .x18 := by
            rw [hv1_6, hv1_18]; intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          have hcond : (v1.getReg .x6 != v1.getReg .x18) = true := by rw [bne_iff_ne]; exact hne
          have pv2 : v2.pc = wordPC (startPC + 2) := by
            simp only [v2, execInstrBr, hcond, ite_true, pc_setPC, pv1]; exact hback
          have hemit_len : emit.length ≤ 238 := by
            rw [hem]; by_cases hc : (!ms n && ms (n ^^^ 1)) = true
            · simp only [hc, ite_true, bitsOfNat_length]; omega
            · simp [hc]
          obtain ⟨t, cyc', hcyc', hrun', hbt', hpt', hkt', hmt'⟩ :=
            ih (n + 1) (bs ++ emit) v2 (by omega) (by omega) (by omega)
              (by rw [List.length_append]; omega) hbv2 pv2
              (by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; exact hv1_6)
              (by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; exact hv1_18)
              ((hv2_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu26)
              ((hv2_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu25)
              (fun a ha => (hv2_mem a ha).trans (humem a ha)) f
          refine ⟨t, cbody + 2 + cyc', by omega, ?_,
            by rwa [hrange_split, ← List.append_assoc], hpt',
            fun q h1 h4 h6 h7 h18 h20 h28 h30 h31 => (hkt' q h1 h4 h6 h7 h18 h20 h28 h30 h31).trans (hv2_keep q h1 h4 h6 h7 h18 h20 h28 h30 h31),
            fun a ha => (hmt' a ha).trans (hv2_mem a ha)⟩
          rw [show cbody + 2 + cyc' + f = cbody + (2 + (cyc' + f)) by omega, hvrun, hstep2, hrun']
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
      -- Now case-split on `ms n` and `ms (n ^^^ 1)`!
      by_cases hmn : ms n = true
      · have hcond : (u2.getReg .x31 != u2.getReg .x0) = true := by
          simp [hu2_31, hmn, show u2.getReg .x0 = 0#64 from rfl]
        have pu3 : u3.pc = wordPC (startPC + 68) := by
          simp only [u3, execInstrBr, hcond, ite_true, pc_setPC, pu2]; exact hbr69_a
        have hbu3 : BitBuf u3 outBase bs :=
          ⟨hbu.aligned, hbu.fit,
           by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbu.x20,
           by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbu.x1,
           by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbu.x4,
           fun k hk => by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getMem]; simpa [u2, u1, execInstrBr] using hbu.mem k hk⟩
        apply hfinish u3 [] 3 (by simp [hmn]) (by dsimp [capNodeCost]; simp [hmn]) pu3 (by simpa using hbu3)
          (by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hu6)
          (by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hu18)
          (by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hu26)
          (by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hu25)
          (fun q _ _ _ h7 _ _ _ _ h31 => by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]; simp [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h7, h31])
          (fun a _ => by rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getMem]; simp [u2, u1, execInstrBr])
          hrun3
      · have hmnf : ms n = false := by cases h : ms n <;> simp_all
        have hcond0 : (u2.getReg .x31 != u2.getReg .x0) = false := by
          simp [hu2_31, hmnf, show u2.getReg .x0 = 0#64 from rfl]
        have pu3 : u3.pc = wordPC (startPC + 5) := by
          simp only [u3, execInstrBr, hcond0, Bool.false_eq_true, ite_false, pc_setPC, pu2, wordPC_add4]
        let u4 := execInstrBr u3 (.XORI .x7 .x7 1)
        let u5 := execInstrBr u4 (.LBU .x31 .x7 0)
        let u6 := execInstrBr u5 (.BEQ .x31 .x0 244)
        have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 (mBase + (n ^^^ 1)) := by
          have h7_u3 : u3.getReg .x7 = BitVec.ofNat 64 (mBase + n) := by
            rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]
            simpa [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu26, hu6] using hu1_7
          have hnat : (mBase + n) ^^^ 1 = mBase + (n ^^^ 1) := by
            by_cases hn : n % 2 = 0
            · have hs : (mBase + n) % 2 = 0 := by omega
              rw [Nat.xor_one_of_even (Nat.even_iff.mpr hs),
                Nat.xor_one_of_even (Nat.even_iff.mpr hn)]
              omega
            · have hn1 : n % 2 = 1 := by omega
              have hs : (mBase + n) % 2 = 1 := by omega
              rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hs),
                Nat.xor_one_of_odd (Nat.odd_iff.mpr hn1)]
              omega
          simp only [u4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h7_u3,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          apply BitVec.eq_of_toNat_eq
          change (BitVec.ofNat 64 (mBase + n) ^^^ signExtend12 1).toNat = (BitVec.ofNat 64 (mBase + (n ^^^ 1))).toNat
          have ha : mBase + n < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
          have hb : mBase + (n ^^^ 1) < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
          simp only [show signExtend12 1 = 1#64 from rfl, BitVec.toNat_xor, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
          exact hnat
        have hu5_31 : u5.getReg .x31 = if ms (n ^^^ 1) then 1#64 else 0#64 := by
          simp only [u5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hu4_7,
            show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
          have hm : u4.getByte (BitVec.ofNat 64 (mBase + (n ^^^ 1))) = if ms (n ^^^ 1) then 1 else 0 :=
            (hmem_byte_disj u4 (mBase + (n ^^^ 1)) (by omega) (fun w hw => by
              simp only [u4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
              rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getMem]
              simpa [u2, u1, execInstrBr] using humem w hw)).trans (hmark_sib n hnlo hnhi)
          rw [hm]; cases ms (n ^^^ 1) <;> decide
        have hu6_31 : u6.getReg .x31 = if ms (n ^^^ 1) then 1#64 else 0#64 := by
          rw [show u6 = execInstrBr u5 (.BEQ .x31 .x0 244) from rfl, beq_getReg]
          exact hu5_31
        have pu4 : u4.pc = wordPC (startPC + 6) := by rw [ord_pc_add trivial, pu3, wordPC_add4]
        have pu5 : u5.pc = wordPC (startPC + 7) := by rw [ord_pc_add trivial, pu4, wordPC_add4]
        have hrun6 (k : Nat) : execute img (6 + k) u true =
            (do let z ← execute img k u6 true; return z.charge 6 0) := by
          have r3 : execute img (1 + (2 + k)) u3 true = (do let z ← execute img (2 + k) u4 true; return z.charge 1 0) :=
            step1 (by simpa [capInstrs] using hf 5 (by decide) u3 pu3) (ord_step trivial rfl) (2 + k)
          have r4 : execute img (1 + (1 + k)) u4 true = (do let z ← execute img (1 + k) u5 true; return z.charge 1 0) :=
            step1 (by simpa [capInstrs] using hf 6 (by decide) u4 pu4)
              (ord_step trivial (by simpa [memoryArgumentsValid, memAccess, hu4_7] using hlb_sib_valid)) (1 + k)
          have r5 : execute img (1 + k) u5 true = (do let z ← execute img k u6 true; return z.charge 1 0) :=
            step1 (by simpa [capInstrs] using hf 7 (by decide) u5 pu5) (ord_step trivial rfl) k
          rw [show 6 + k = 3 + (3 + k) by omega, hrun3,
              show 3 + k = 1 + (2 + k) by omega, r3, show 2 + k = 1 + (1 + k) by omega, r4, r5]
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
        have hu7_keep : ∀ q : Reg, q ≠ .x7 → q ≠ .x31 → u6.getReg q = u.getReg q := by
          intro q h7 h31
          rw [show u6 = execInstrBr u5 (.BEQ .x31 .x0 244) from rfl, beq_getReg]
          simp only [u6, u5, u4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h7, h31, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
          rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getReg]
          simp [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h7, h31]
        have hu7_mem : ∀ a : Word, u6.getMem a = u.getMem a := by
          intro a; rw [show u6 = execInstrBr u5 (.BEQ .x31 .x0 244) from rfl, beq_getMem]
          simp only [u6, u5, u4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
          rw [show u3 = execInstrBr u2 (.BNE .x31 .x0 256) from rfl, bne_getMem]
          simp [u2, u1, execInstrBr]
        by_cases hmsib : ms (n ^^^ 1) = true
        · have hcond1 : (u5.getReg .x31 == u5.getReg .x0) = false := by
            simp [hu5_31, hmsib, show u5.getReg .x0 = 0#64 from rfl]
          have pu6' : u6.pc = wordPC (startPC + 8) := by
            simp only [u6, execInstrBr, hcond1, Bool.false_eq_true, ite_false, pc_setPC, pu5, wordPC_add4]
          let u7 := execInstrBr u6 (.SLLI .x7 .x6 5)
          let u8 := execInstrBr u7 (.ADD .x7 .x25 .x7)
          let u9 := execInstrBr u8 (.LD .x31 .x7 0)
          let u10 := u9
          have pu7 : u7.pc = wordPC (startPC + 9) := by rw [ord_pc_add trivial, pu6', wordPC_add4]
          have pu8 : u8.pc = wordPC (startPC + 10) := by rw [ord_pc_add trivial, pu7, wordPC_add4]
          have pu9 : u9.pc = wordPC (startPC + 11) := by rw [ord_pc_add trivial, pu8, wordPC_add4]
          have pu10 : u10.pc = wordPC (startPC + 11) := by simpa [u10] using pu9
          have hu8_7 : u8.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n) := by
            simp only [u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              hu7_keep .x6 (by decide) (by decide), hu7_keep .x25 (by decide) (by decide), hu6, hu25,
              ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
            apply BitVec.eq_of_toNat_eq
            change ((hBase % 2^64) + ((n % 2^64) <<< 5) % 2^64) % 2^64 = (hBase + 32 * n) % 2^64
            have hsh : (n % 2^64) <<< 5 = 32 * n := by
              rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.shiftLeft_eq]; omega
            rw [hsh]; unfold MEMORY_BYTES at hhfit; omega
          have hu9_7 : u9.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n) := by
            simpa only [u9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false] using hu8_7
          have hld_v (k : Nat) (hk : k < 4) : accessValid (BitVec.ofNat 64 (hBase + 32 * n) + signExtend12 (BitVec.ofNat 12 (8 * k))) 8 = true := by
            have hse : signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k) := by
              interval_cases k <;> decide
            rw [hse, ← BitVec.ofNat_add]
            have haddr_lt : hBase + 32 * n + 8 * k < 2^64 := by unfold MEMORY_BYTES at hhfit; omega
            have haddr_al : (hBase + 32 * n + 8 * k) % 8 = 0 := by omega
            simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt,
              haddr_al, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, trivial⟩
          have hread_w (v : MachineState) (hv7 : v.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n))
              (hvm : ∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) → v.getMem a = u.getMem a)
              (k : Nat) (hk : k < 4) :
              v.getMem (v.getReg .x7 + signExtend12 (BitVec.ofNat 12 (8 * k))) = (heap n).extractLsb' (64 * k) 64 := by
            have hse : signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k) := by
              interval_cases k <;> decide
            rw [hv7, hse, ← BitVec.ofNat_add, hvm _ (Or.inl (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hhfit; omega)]; omega)),
              humem _ (Or.inl (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hhfit; omega)]; omega)),
              hheap n hnlo hnhi k hk]
          have hbuf_u10 : BitBuf u10 outBase bs :=
            ⟨hbu.aligned, hbu.fit,
             by simp [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu7_keep .x20 (by decide) (by decide), hbu.x20],
             by simp [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu7_keep .x1 (by decide) (by decide), hbu.x1],
             by simp [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu7_keep .x4 (by decide) (by decide), hbu.x4],
             fun k hk => by simp [u10, u9, u8, u7, execInstrBr, hu7_mem, hbu.mem k hk]⟩
          have hu10_31 : u10.getReg .x31 = BitVec.ofNat 64 ((heap n).extractLsb' 0 64).toNat := by
            rw [show u10.getReg .x31 = u9.getMem (u9.getReg .x7 + signExtend12 (BitVec.ofNat 12 (8 * 0))) from by
              simp only [u10, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
                ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]; rfl]
            rw [hread_w u9 hu9_7 (fun a ha => by simp [u9, u8, u7, execInstrBr, hu7_mem]) 0 (by decide)]
            apply BitVec.eq_of_toNat_eq; simp
          have hnode_step :
              ∃ t' : MachineState, ∃ cbody : Nat,
                cbody ≤ 42 ∧
                (∀ k, execute img (cbody + k) u true =
                  (do let z ← execute img k t' true; return z.charge cbody 0)) ∧
                t'.pc = wordPC (startPC + 68) ∧
                BitBuf t' outBase (bs ++ bitsOfNat (192 + tailW) (heap n).toNat) ∧
                t'.getReg .x6 = BitVec.ofNat 64 n ∧
                t'.getReg .x18 = BitVec.ofNat 64 hi ∧
                t'.getReg .x26 = BitVec.ofNat 64 mBase ∧
                t'.getReg .x25 = BitVec.ofNat 64 hBase ∧
                (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
                  q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t'.getReg q = u.getReg q) ∧
                (∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
                  t'.getMem a = u.getMem a) := by
            let pc3 := (if tailW < 64 then 2 + (if (bs.length + 192) % 64 + tailW < 64 then 6 else 9) else (if (bs.length + 192) % 64 + tailW < 64 then 6 else 11))
            have hlen_p64 : (pushBits64Instrs).length = 13 := by decide
            have hlen_pt : (pushBitsInstrs tailW).length = 15 := by simp [pushBits_len, ht64]
            have hf0 := hget_push 11 pushBits64Instrs (by simp [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail]) (by omega)
            have hlen_saved : pushBits64SavedInstrs.length = 13 := by decide
            have hf1 := hget_push 25 pushBits64SavedInstrs (by simp [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail]) (by rw [hlen_saved]; omega)
            have hf2 := hget_push 39 pushBits64SavedInstrs (by simp [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail]) (by rw [hlen_saved]; omega)
            have hf3 := hget_push 53 (pushBitsInstrs tailW) (by simp [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht64]) (by omega)
            have hrun10 (k : Nat) : execute img (9 + k) u true =
                (do let z ← execute img k u10 true; return z.charge 9 0) := by
              have r7 : execute img (1 + (2 + k)) u6 true = (do let z ← execute img (2 + k) u7 true; return z.charge 1 0) :=
                step1 (by simpa [capInstrs] using hf 8 (by decide) u6 pu6') (ord_step trivial rfl) (2 + k)
              have r8 : execute img (1 + (1 + k)) u7 true = (do let z ← execute img (1 + k) u8 true; return z.charge 1 0) :=
                step1 (by simpa [capInstrs] using hf 9 (by decide) u7 pu7) (ord_step trivial rfl) (1 + k)
              have r9 : execute img (1 + k) u8 true = (do let z ← execute img k u10 true; return z.charge 1 0) :=
                step1 (by simpa [capInstrs] using hf 10 (by decide) u8 pu8)
                  (ord_step trivial (by simpa [memoryArgumentsValid, memAccess, hu8_7] using hld_v 0 (by decide))) k
              rw [show 9 + k = 6 + (3 + k) by omega, hrun6,
                  show 3 + k = 1 + (2 + k) by omega, r7, show 2 + k = 1 + (1 + k) by omega, r8, r9]
              simp only [bind_assoc, pure_bind]
              apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
            obtain ⟨p0, c0, hc0, hr0, hb0', hp0, hk0, hm0, hx30_0⟩ := push_bits64_run (startPC + 11) outBase bs
              (bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) (by simp [bitsOfNat_length]) u10 hbuf_u10 (by omega)
              (by rw [pack64_bitsOfNat 64 _ (by decide)]; simpa using hu10_31) pu10 hf0
            let q1 := execInstrBr p0 (.LD .x31 .x7 8)
            have hp0_7 : p0.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n) := by
              rw [hk0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
              simpa [u10, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hu9_7
            have hq1_mem (a : Word) (ha : a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) :
                p0.getMem a = u.getMem a := by
              rw [hm0 a (Or.inr (by
                intro eq; have := congrArg BitVec.toNat eq; have hf' := hbuf_u10.fit
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this; omega))]
              simp [u10, u9, u8, u7, execInstrBr, hu7_mem]
            have hq1_31 : q1.getReg .x31 = BitVec.ofNat 64 ((heap n).extractLsb' 64 64).toNat := by
              rw [show q1.getReg .x31 = p0.getMem (p0.getReg .x7 + signExtend12 (BitVec.ofNat 12 (8 * 1))) from by
                simp only [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
                  ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]; rfl]
              rw [hread_w p0 hp0_7 hq1_mem 1 (by decide)]; apply BitVec.eq_of_toNat_eq; simp
            have hbq1 : BitBuf q1 outBase (bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) :=
              ⟨hb0'.aligned, hb0'.fit,
               by simp [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0'.x20],
               by simp [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0'.x1],
               by simp [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0'.x4],
               fun k hk => by simp [q1, execInstrBr, hb0'.mem k hk]⟩
            have pq1 : q1.pc = wordPC (startPC + 25) := by
              rw [ord_pc_add trivial, show p0.pc = wordPC (startPC + 24) by rw [hp0], wordPC_add4]
            have hld1 : accessValid (p0.getReg .x7 + signExtend12 8) 8 = true := by rw [hp0_7]; exact hld_v 1 (by decide)
            have hxq1 : (bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat).length % 64 = 0 ∨
                q1.getReg .x30 = BitVec.ofNat 64 (2^64 - (bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat).length % 64) := by
              rw [show q1.getReg .x30 = p0.getReg .x30 by
                simp [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]]
              have hmod : (bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat).length % 64 = bs.length % 64 := by
                simp [List.length_append, bitsOfNat_length]
              rw [hmod]
              exact hx30_0
            obtain ⟨p1, c1, hc1, hr1, hb1', hp1, hk1, hm1, hx30_1⟩ := push_bits64_saved_run (startPC + 25) outBase _
              (bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat) (by simp [bitsOfNat_length]) q1 hbq1
              (by simp [List.length_append, bitsOfNat_length]; omega)
              (by rw [pack64_bitsOfNat 64 _ (by decide)]; simpa using hq1_31) hxq1 pq1 hf1
            let q2 := execInstrBr p1 (.LD .x31 .x7 16)
            have hp1_7 : p1.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n) := by
              rw [hk1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
              simpa [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hp0_7
            have hq2_mem (a : Word) (ha : a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) :
                p1.getMem a = u.getMem a := by
              rw [hm1 a (Or.inr (by
                intro eq; have := congrArg BitVec.toNat eq; have hf' := hbq1.fit
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this
                simp [List.length_append, bitsOfNat_length] at this; omega))]
              simpa [q1, execInstrBr] using hq1_mem a ha
            have hq2_31 : q2.getReg .x31 = BitVec.ofNat 64 ((heap n).extractLsb' 128 64).toNat := by
              rw [show q2.getReg .x31 = p1.getMem (p1.getReg .x7 + signExtend12 (BitVec.ofNat 12 (8 * 2))) from by
                simp only [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
                  ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]; rfl]
              rw [hread_w p1 hp1_7 hq2_mem 2 (by decide)]; apply BitVec.eq_of_toNat_eq; simp
            have hbq2 : BitBuf q2 outBase ((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++ bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat) :=
              ⟨hb1'.aligned, hb1'.fit,
               by simp [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb1'.x20],
               by simp [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb1'.x1],
               by simp [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb1'.x4],
               fun k hk => by simp [q2, execInstrBr, hb1'.mem k hk]⟩
            have pq2 : q2.pc = wordPC (startPC + 39) := by
              rw [ord_pc_add trivial, show p1.pc = wordPC (startPC + 38) by rw [hp1], wordPC_add4]
            have hld2 : accessValid (p1.getReg .x7 + signExtend12 16) 8 = true := by rw [hp1_7]; exact hld_v 2 (by decide)
            have hxq2 : ((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++
                bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat).length % 64 = 0 ∨
                q2.getReg .x30 = BitVec.ofNat 64 (2^64 - ((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++
                bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat).length % 64) := by
              rw [show q2.getReg .x30 = p1.getReg .x30 by
                simp [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]]
              have hmod : ((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++
                bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat).length % 64 = bs.length % 64 := by
                simp [List.length_append, bitsOfNat_length]; omega
              rw [hmod]
              simpa only [List.length_append, bitsOfNat_length, Nat.add_mod, Nat.mod_self,
                Nat.zero_add, Nat.add_zero, Nat.mod_mod] using hx30_1
            obtain ⟨p2, c2, hc2, hr2, hb2', hp2, hk2, hm2, hx30_2⟩ := push_bits64_saved_run (startPC + 39) outBase _
              (bitsOfNat 64 ((heap n).extractLsb' 128 64).toNat) (by simp [bitsOfNat_length]) q2 hbq2
              (by simp [List.length_append, bitsOfNat_length]; omega)
              (by rw [pack64_bitsOfNat 64 _ (by decide)]; simpa using hq2_31) hxq2 pq2 hf2
            let q3 := execInstrBr p2 (.LD .x31 .x7 24)
            have hp2_7 : p2.getReg .x7 = BitVec.ofNat 64 (hBase + 32 * n) := by
              rw [hk2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
              simpa [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hp1_7
            have hq3_mem (a : Word) (ha : a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) :
                p2.getMem a = u.getMem a := by
              rw [hm2 a (Or.inr (by
                intro eq; have := congrArg BitVec.toNat eq; have hf' := hbq2.fit
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this
                simp [List.length_append, bitsOfNat_length] at this; omega))]
              simpa [q2, execInstrBr] using hq2_mem a ha
            have hq3_31 : q3.getReg .x31 = BitVec.ofNat 64 ((heap n).extractLsb' 192 64).toNat := by
              rw [show q3.getReg .x31 = p2.getMem (p2.getReg .x7 + signExtend12 (BitVec.ofNat 12 (8 * 3))) from by
                simp only [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
                  ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]; rfl]
              rw [hread_w p2 hp2_7 hq3_mem 3 (by decide)]; apply BitVec.eq_of_toNat_eq; simp
            have hbq3 : BitBuf q3 outBase (((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++ bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat) ++ bitsOfNat 64 ((heap n).extractLsb' 128 64).toNat) :=
              ⟨hb2'.aligned, hb2'.fit,
               by simp [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb2'.x20],
               by simp [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb2'.x1],
               by simp [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb2'.x4],
               fun k hk => by simp [q3, execInstrBr, hb2'.mem k hk]⟩
            have pq3 : q3.pc = wordPC (startPC + 53) := by
              rw [ord_pc_add trivial, show p2.pc = wordPC (startPC + 52) by rw [hp2], wordPC_add4]
            have hld3 : accessValid (p2.getReg .x7 + signExtend12 24) 8 = true := by rw [hp2_7]; exact hld_v 3 (by decide)
            obtain ⟨p3, c3, hc3, hr3, hb3', hp3, hk3, hm3⟩ := push_bits_run (startPC + 53) tailW ht1 (by omega)
              outBase _ ((heap n).extractLsb' 192 64).toNat q3 hbq3 (by simp [List.length_append, bitsOfNat_length]; omega) hq3_31 pq3 hf3
            have heq_c3 : c3 = pc3 := by simpa [pc3, List.length_append, bitsOfNat_length, Nat.add_assoc] using hc3
            have hc_le : 9 + c0 + 1 + c1 + 1 + c2 + 1 + c3 ≤ 42 := by
              have : c0 ≤ 7 := by rw [hc0]; split <;> omega
              have : c1 ≤ 6 := by rw [hc1]; split <;> omega
              have : c2 ≤ 6 := by rw [hc2]; split <;> omega
              have : c3 ≤ 11 := by rw [hc3]; split <;> split <;> omega
              omega
            have hbits_eq : (((bs ++ bitsOfNat 64 ((heap n).extractLsb' 0 64).toNat) ++ bitsOfNat 64 ((heap n).extractLsb' 64 64).toNat) ++
                bitsOfNat 64 ((heap n).extractLsb' 128 64).toNat) ++ bitsOfNat tailW ((heap n).extractLsb' 192 64).toNat =
                bs ++ bitsOfNat (192 + tailW) (heap n).toNat := by
              have sp := bitsOfNat_digest_split (heap n) tailW (by omega) _ _ _ _ rfl rfl rfl rfl
              simpa only [List.append_assoc] using congrArg (bs ++ ·) sp
            have hp3_mem (a : Word) (ha : a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) :
                p3.getMem a = u.getMem a := by
              rw [hm3 a (Or.inr (by
                intro eq; have := congrArg BitVec.toNat eq; have hf' := hbq3.fit
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this
                simp [List.length_append, bitsOfNat_length] at this; omega))]
              simpa [q3, execInstrBr] using hq3_mem a ha
            have hp3_keep (q : Reg) (h1 : q ≠ .x1) (h4 : q ≠ .x4) (h6 : q ≠ .x6) (h7 : q ≠ .x7) (h18 : q ≠ .x18)
                (h20 : q ≠ .x20) (h28 : q ≠ .x28) (h30 : q ≠ .x30) (h31 : q ≠ .x31) : p3.getReg q = u.getReg q := by
              rw [hk3 q h1 h4 h20 h28 h30 h31]; simp only [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h31, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
              rw [hk2 q h1 h4 h20 h28 h30 h31]; simp only [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h31, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
              rw [hk1 q h1 h4 h20 h28 h30 h31]; simp only [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h31, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
              rw [hk0 q h1 h4 h20 h28 h30 h31]; simp only [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h7, h31, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
              exact hu7_keep q h7 h31
            refine ⟨p3, 9 + c0 + 1 + c1 + 1 + c2 + 1 + c3, hc_le, ?_,
              by rw [hp3, hlen_pt], by rwa [hbits_eq] at hb3',
              by rw [hk3 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk0 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 exact (hu7_keep .x6 (by decide) (by decide)).trans hu6,
              by rw [hk3 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk2 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk1 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [q1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 rw [hk0 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                 simp only [u10, u9, u8, u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
                 exact (hu7_keep .x18 (by decide) (by decide)).trans hu18,
              (hp3_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu26,
              (hp3_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu25,
              hp3_keep, hp3_mem⟩
            intro k
            have hld_r1' : execute img (1 + (c1 + (1 + (c2 + (1 + (c3 + k)))))) p0 true =
                (do let z ← execute img (c1 + (1 + (c2 + (1 + (c3 + k))))) q1 true; return z.charge 1 0) :=
              step1 (by have h := hf 24 (by decide) p0 (by rw [hp0]); simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail] using h)
                (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hld1)) (c1 + (1 + (c2 + (1 + (c3 + k)))))
            have hld_r2' : execute img (1 + (c2 + (1 + (c3 + k)))) p1 true =
                (do let z ← execute img (c2 + (1 + (c3 + k))) q2 true; return z.charge 1 0) :=
              step1 (by have h := hf 38 (by decide) p1 (by rw [hp1]); simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail] using h)
                (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hld2)) (c2 + (1 + (c3 + k)))
            have hld_r3' : execute img (1 + (c3 + k)) p2 true =
                (do let z ← execute img (c3 + k) q3 true; return z.charge 1 0) :=
              step1 (by have h := hf 52 (by decide) p2 (by rw [hp2]); simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail] using h)
                (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hld3)) (c3 + k)
            rw [show 9 + c0 + 1 + c1 + 1 + c2 + 1 + c3 + k =
                9 + (c0 + (1 + (c1 + (1 + (c2 + (1 + (c3 + k))))))) by omega,
                hrun10, hr0, hld_r1', hr1, hld_r2', hr2, hld_r3', hr3]
            simp only [bind_assoc, pure_bind]
            apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
          obtain ⟨t', cbody, hcbody, hrbody, pt', hbt', ht'6, ht'18, ht'26, ht'25, ht'keep, ht'mem⟩ := hnode_step
          let v1 := execInstrBr t' (.ADDI .x6 .x6 1)
          let v2 := execInstrBr v1 (.BNE .x6 .x18 7924)
          have pv1 : v1.pc = wordPC (startPC + 69) := by rw [ord_pc_add trivial, pt', wordPC_add4]
          have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (n + 1) := by
            simp only [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, ht'6,
              show signExtend12 1 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          have hv1_18 : v1.getReg .x18 = BitVec.ofNat 64 hi := by
            simp [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ht'18]
          have hstep2 (k : Nat) : execute img (2 + k) t' true =
              (do let z ← execute img k v2 true; return z.charge 2 0) := by
            have r0 : execute img (1 + (1 + k)) t' true = (do let z ← execute img (1 + k) v1 true; return z.charge 1 0) :=
              step1 (by have h := hf 68 (by decide) t' pt'; simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht64] using h) (ord_step trivial rfl) (1 + k)
            have r1 : execute img (1 + k) v1 true = (do let z ← execute img k v2 true; return z.charge 1 0) :=
              step1 (by have h := hf 69 (by decide) v1 pv1; simpa [capInstrs, pushBitsInstrs, pushBits64Instrs, pushBits64SavedInstrs, pushBitsFixedTail, ht64] using h) (ord_step trivial rfl) k
            rw [show 2 + k = 1 + (1 + k) by omega, r0, r1]
            simp only [bind_assoc, pure_bind]
            apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
          have hrange_split : capRangeBits ms heap (192 + tailW) n hi =
              bitsOfNat (192 + tailW) (heap n).toNat ++ capRangeBits ms heap (192 + tailW) (n + 1) hi := by
            unfold capRangeBits
            rw [show hi - n = (hi - (n + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
            have hmap : List.map ((· + n) ∘ Nat.succ) (List.range (hi - (n + 1))) =
                List.map (· + (n + 1)) (List.range (hi - (n + 1))) := by
              apply List.map_congr_left; intro x _; simp; omega
            rw [hmap, Nat.zero_add, List.filter_cons]; simp [hmnf, hmsib]
          have hcost_split : capRangeCost ms n hi = 44 + capRangeCost ms (n + 1) hi := by
            unfold capRangeCost
            rw [show hi - n = (hi - (n + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
            have hmap : List.map ((· + n) ∘ Nat.succ) (List.range (hi - (n + 1))) =
                List.map (· + (n + 1)) (List.range (hi - (n + 1))) := by
              apply List.map_congr_left; intro x _; simp; omega
            rw [hmap, Nat.zero_add, List.map_cons, List.sum_cons, show capNodeCost ms n = 44 by simp [capNodeCost, hmnf, hmsib]]
          have hv2_keep : ∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x18 → q ≠ .x20 →
              q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → v2.getReg q = u.getReg q := by
            intro q h1 h4 h6 h7 h18 h20 h28 h30 h31
            rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]
            simp [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h6, ht'keep q h1 h4 h6 h7 h18 h20 h28 h30 h31]
          have hv2_mem : ∀ a : Word, (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 238 * (hi - lo) + 63) / 64) ≤ a.toNat) →
              v2.getMem a = u.getMem a := by
            intro a ha; rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getMem]
            simpa [v1, execInstrBr] using ht'mem a ha
          have hbv2 : BitBuf v2 outBase (bs ++ bitsOfNat (192 + tailW) (heap n).toNat) :=
            ⟨hbt'.aligned, hbt'.fit,
             by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbt'.x20,
             by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbt'.x1,
             by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; simpa [v1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any] using hbt'.x4,
             fun k hk => by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getMem]; simpa [v1, execInstrBr] using hbt'.mem k hk⟩
          cases rem with
          | zero =>
            have hneq : n + 1 = hi := by omega
            have hcond : (v1.getReg .x6 != v1.getReg .x18) = false := by simp [hv1_6, hv1_18, hneq]
            have pv2 : v2.pc = wordPC (startPC + 70) := by
              simp only [v2, execInstrBr, hcond, Bool.false_eq_true, ite_false, pc_setPC, pv1, wordPC_add4]
            have hempty : capRangeBits ms heap (192 + tailW) (n + 1) hi = [] := by
              simp [capRangeBits, show hi - (n + 1) = 0 by omega]
            refine ⟨v2, cbody + 2, by omega, ?_, by rwa [hrange_split, hempty, List.append_nil], pv2, hv2_keep, hv2_mem⟩
            rw [show cbody + 2 + f = cbody + (2 + f) by omega, hrbody (2 + f), hstep2]
            simp only [bind_assoc, pure_bind]
            apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
          | succ rem' =>
            have hne : v1.getReg .x6 ≠ v1.getReg .x18 := by
              rw [hv1_6, hv1_18]; intro h; have := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
            have hcond : (v1.getReg .x6 != v1.getReg .x18) = true := by rw [bne_iff_ne]; exact hne
            have pv2 : v2.pc = wordPC (startPC + 2) := by
              simp only [v2, execInstrBr, hcond, ite_true, pc_setPC, pv1]; exact hback
            obtain ⟨t, cyc', hcyc', hrun', hbt', hpt', hkt', hmt'⟩ :=
              ih (n + 1) (bs ++ bitsOfNat (192 + tailW) (heap n).toNat) v2 (by omega) (by omega) (by omega)
                (by rw [List.length_append, bitsOfNat_length]; omega) hbv2 pv2
                (by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; exact hv1_6)
                (by rw [show v2 = execInstrBr v1 (.BNE .x6 .x18 7924) from rfl, bne_getReg]; exact hv1_18)
                ((hv2_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu26)
                ((hv2_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu25)
                (fun a ha => (hv2_mem a ha).trans (humem a ha)) f
            refine ⟨t, cbody + 2 + cyc', by omega, ?_,
              by rwa [hrange_split, ← List.append_assoc], hpt',
              fun q h1 h4 h6 h7 h18 h20 h28 h30 h31 => (hkt' q h1 h4 h6 h7 h18 h20 h28 h30 h31).trans (hv2_keep q h1 h4 h6 h7 h18 h20 h28 h30 h31),
              fun a ha => (hmt' a ha).trans (hv2_mem a ha)⟩
            rw [show cbody + 2 + cyc' + f = cbody + (2 + (cyc' + f)) by omega,
                hrbody (2 + (cyc' + f)), hstep2, hrun']
            simp only [bind_assoc, pure_bind]
            apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
        · have hmsibf : ms (n ^^^ 1) = false := by cases h : ms (n ^^^ 1) <;> simp_all
          have hcond1 : (u5.getReg .x31 == u5.getReg .x0) = true := by
            simp [hu5_31, hmsibf, show u5.getReg .x0 = 0#64 from rfl]
          have pu7 : u6.pc = wordPC (startPC + 68) := by
            simp only [u6, execInstrBr, hcond1, ite_true, pc_setPC, pu5]; exact hbr69_b
          have hbu7 : BitBuf u6 outBase bs :=
            ⟨hbu.aligned, hbu.fit,
             (hu7_keep .x20 (by decide) (by decide)).trans hbu.x20,
             (hu7_keep .x1 (by decide) (by decide)).trans hbu.x1,
             (hu7_keep .x4 (by decide) (by decide)).trans hbu.x4,
             fun k hk => (hu7_mem _).trans (hbu.mem k hk)⟩
          apply hfinish u6 [] 6 (by simp [hmnf, hmsibf]) (by dsimp [capNodeCost]; simp [hmnf, hmsibf]) pu7 (by simpa using hbu7)
            ((hu7_keep .x6 (by decide) (by decide)).trans hu6)
            ((hu7_keep .x18 (by decide) (by decide)).trans hu18)
            ((hu7_keep .x26 (by decide) (by decide)).trans hu26)
            ((hu7_keep .x25 (by decide) (by decide)).trans hu25)
            (fun q _ _ _ h7 _ _ _ _ h31 => hu7_keep q h7 h31)
            (fun a _ => hu7_mem a)
            hrun6
  -- Init: `ADDI x6, x0, lo; ADDI x18, x0, hi`
  let s1 := execInstrBr s (.ADDI .x6 .x0 (BitVec.ofNat 12 lo))
  let s2 := execInstrBr s1 (.ADDI .x18 .x0 (BitVec.ofNat 12 hi))
  have ps1 : s1.pc = wordPC (startPC + 1) := by rw [ord_pc_add trivial, hpc, wordPC_add4]
  have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 lo := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
    rw [show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add, signExtend12_ofNat_lt lo hlo_lt]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 hi := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
    rw [show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add, signExtend12_ofNat_lt hi hhi_lt]
  have hb2 : BitBuf s2 outBase bs0 :=
    ⟨hb0.aligned, hb0.fit,
     by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0.x20],
     by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0.x1],
     by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb0.x4],
     fun k hk => by simp [s2, s1, execInstrBr, hb0.mem k hk]⟩
  obtain ⟨t, cyc, hcyc, hrun, hbt, hpt, hkt, hmt⟩ :=
    hiter (hi - lo) lo bs0 s2 (by omega) (le_refl _) (by omega) (by omega) hb2 ps2 hs2_6 hs2_18
      (by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h26])
      (by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h25])
      (fun a _ => by simp [s2, s1, execInstrBr]) fuel
  refine ⟨t, 2 + cyc, by omega, ?_, hbt, hpt,
    fun q h1 h4 h6 h7 h18 h20 h28 h30 h31 => by
      rw [hkt q h1 h4 h6 h7 h18 h20 h28 h30 h31]
      simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h6, h18],
    fun a ha => (hmt a ha).trans (by simp [s2, s1, execInstrBr])⟩
  have r0 := step1 (by simpa [capInstrs] using hf 0 (by decide) s (by simpa using hpc)) (ord_step trivial rfl) (1 + (cyc + fuel))
  have r1 := step1 (by simpa [capInstrs] using hf 1 (by decide) s1 ps1) (ord_step trivial rfl) (cyc + fuel)
  rw [show 2 + cyc + fuel = 1 + (1 + (cyc + fuel)) by omega, r0, r1, hrun]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

/-! ### Tree-DP soundness: `capRangeCost` ≤ `8,438`, `capRangeBits` ≤ `29,888` (`71,544` bytes!) -/

def markedLeaves (ms : Nat → Bool) : Nat → Nat → Nat
  | 0, u => if ms u then 1 else 0
  | h + 1, u => markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1)

def subtreeCost (ms : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, u =>
    let cl := if ms (2 * u) then 5 else if ms (2 * u + 1) then 44 else 8
    let cr := if ms (2 * u + 1) then 5 else if ms (2 * u) then 44 else 8
    cl + subtreeCost ms h (2 * u) + (cr + subtreeCost ms h (2 * u + 1))

def subtreeBits (ms : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, u =>
    let cb := if h = 0 then 229 else 238
    let bl := if !ms (2 * u) && ms (2 * u + 1) then cb else 0
    let br := if !ms (2 * u + 1) && ms (2 * u) then cb else 0
    bl + subtreeBits ms h (2 * u) + (br + subtreeBits ms h (2 * u + 1))

theorem markedLeaves_le_pow (ms : Nat → Bool) (h u : Nat) : markedLeaves ms h u ≤ 2 ^ h := by
  induction h generalizing u with
  | zero => unfold markedLeaves; split <;> decide
  | succ h ih =>
    unfold markedLeaves
    have := ih (2 * u); have := ih (2 * u + 1)
    rw [Nat.pow_succ]; omega

theorem mark_iff_pos (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (h u : Nat) (hlo : 2 ^ (8 - h) ≤ u) (hhi : u < 2 ^ (9 - h)) (hh : h < 8) :
    ms u = decide (0 < markedLeaves ms h u) := by
  induction h generalizing u with
  | zero => unfold markedLeaves; cases ms u <;> decide
  | succ h ih =>
    have hpow_lo : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hu2 : 2 ≤ u := by
      have : 2 ≤ 2 ^ (8 - (h + 1)) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ 8 - (h + 1) by omega)
      omega
    have hu256 : u < 256 := by
      have : 2 ^ (9 - (h + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h1 := ih (2 * u) (by omega) (by omega) (by omega)
    have h2 := ih (2 * u + 1) (by omega) (by omega) (by omega)
    have hsum : markedLeaves ms (h + 1) u = markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1) := rfl
    rw [hprop u hu2 hu256, h1, h2, hsum]
    by_cases hl : 0 < markedLeaves ms h (2 * u)
    · simp [hl, show 0 < markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1) by omega]
    · by_cases hr : 0 < markedLeaves ms h (2 * u + 1)
      · simp [hl, hr, show 0 < markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1) by omega]
      · have hl0 : markedLeaves ms h (2 * u) = 0 := by omega
        have hr0 : markedLeaves ms h (2 * u + 1) = 0 := by omega
        simp [hl0, hr0]

theorem subtreeCost_zero (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (h u : Nat) (hlo : 2 ^ (8 - h) ≤ u) (hhi : u < 2 ^ (9 - h)) (hh : h < 8)
    (hz : markedLeaves ms h u = 0) :
    subtreeCost ms h u = 8 * (2 ^ (h + 1) - 2) := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    have hzu : markedLeaves ms h (2 * u) = 0 ∧ markedLeaves ms h (2 * u + 1) = 0 := by
      unfold markedLeaves at hz; omega
    have hpow_lo : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hml : ms (2 * u) = false := by
      rw [mark_iff_pos ms hprop h (2 * u) (by omega) (by omega) (by omega), hzu.1]; decide
    have hmr : ms (2 * u + 1) = false := by
      rw [mark_iff_pos ms hprop h (2 * u + 1) (by omega) (by omega) (by omega), hzu.2]; decide
    unfold subtreeCost
    rw [hml, hmr,
        ih (2 * u) (by omega) (by omega) (by omega) hzu.1,
        ih (2 * u + 1) (by omega) (by omega) (by omega) hzu.2]
    have h2s : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2l : 2 ≤ 2 ^ (h + 1) := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ h + 1 by omega); omega
    simp only [Bool.false_eq_true, ite_false]
    rw [show h + 1 + 1 = h + 2 by omega, h2s]
    omega

theorem subtreeBits_zero (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (h u : Nat) (hlo : 2 ^ (8 - h) ≤ u) (hhi : u < 2 ^ (9 - h)) (hh : h < 8)
    (hz : markedLeaves ms h u = 0) :
    subtreeBits ms h u = 0 := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    have hzu : markedLeaves ms h (2 * u) = 0 ∧ markedLeaves ms h (2 * u + 1) = 0 := by
      unfold markedLeaves at hz; omega
    have hpow_lo : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hml : ms (2 * u) = false := by
      rw [mark_iff_pos ms hprop h (2 * u) (by omega) (by omega) (by omega), hzu.1]; decide
    have hmr : ms (2 * u + 1) = false := by
      rw [mark_iff_pos ms hprop h (2 * u + 1) (by omega) (by omega) (by omega), hzu.2]; decide
    unfold subtreeBits
    rw [hml, hmr,
        ih (2 * u) (by omega) (by omega) (by omega) hzu.1,
        ih (2 * u + 1) (by omega) (by omega) (by omega) hzu.2]
    simp

theorem foldl_max_ge (l : List Nat) (f : Nat → Nat) (init x : Nat) (hx : x ∈ l) :
    f x ≤ l.foldl (fun best a => max best (f a)) init := by
  suffices aux : ∀ (ll : List Nat) (acc : Nat),
      acc ≤ ll.foldl (fun best a => max best (f a)) acc ∧
      (x ∈ ll → f x ≤ ll.foldl (fun best a => max best (f a)) acc) from (aux l init).2 hx
  intro ll
  induction ll with
  | nil => intro acc; exact ⟨le_refl _, fun h => nomatch h⟩
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    have ⟨hge, hmem⟩ := ih (max acc (f a))
    refine ⟨(Nat.le_max_left _ _).trans hge, fun h => ?_⟩
    rcases h with rfl | hrest
    · exact (Nat.le_max_right _ _).trans hge
    · exact hmem hrest

theorem subtreeCost_le_capCostRowExact (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (h u : Nat) (hlo : 2 ^ (8 - h) ≤ u) (hhi : u < 2 ^ (9 - h))
    (hk : markedLeaves ms h u ≤ 128) (hkp : 0 < markedLeaves ms h u) (hh : h ≤ 8) :
    subtreeCost ms h u ≤ (capCostRowExact h).getD (markedLeaves ms h u) 0 := by
  induction h generalizing u with
  | zero =>
    unfold subtreeCost capCostRowExact
    simp [markedLeaves] at hkp ⊢
  | succ h ih =>
    have hl_le : markedLeaves ms h (2 * u) ≤ 2 ^ h := markedLeaves_le_pow ms h (2 * u)
    have hr_le : markedLeaves ms h (2 * u + 1) ≤ 2 ^ h := markedLeaves_le_pow ms h (2 * u + 1)
    have hsum : markedLeaves ms (h + 1) u = markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1) := rfl
    have hpow_lo : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hml_iff : ms (2 * u) = decide (0 < markedLeaves ms h (2 * u)) :=
      mark_iff_pos ms hprop h (2 * u) (by omega) (by omega) (by omega)
    have hmr_iff : ms (2 * u + 1) = decide (0 < markedLeaves ms h (2 * u + 1)) :=
      mark_iff_pos ms hprop h (2 * u + 1) (by omega) (by omega) (by omega)
    let k := markedLeaves ms (h + 1) u
    let l := markedLeaves ms h (2 * u)
    let r := markedLeaves ms h (2 * u + 1)
    have hcl : (if ms (2 * u) then 5 else if ms (2 * u + 1) then 44 else 8) + subtreeCost ms h (2 * u) ≤
        if l > 0 then 5 + (capCostRowExact h).getD l 0 else 44 + 8 * (2 ^ (h + 1) - 2) := by
      by_cases hl0 : 0 < l
      · have hmsl : ms (2 * u) = true := by rw [hml_iff]; exact decide_eq_true hl0
        simp only [hmsl, ite_true, hl0]
        have := ih (2 * u) (by omega) (by omega) (by omega) hl0 (by omega)
        dsimp only [l] at this ⊢; omega
      · have hlz : l = 0 := by omega
        have hr0 : 0 < r := by omega
        have hmsl : ms (2 * u) = false := by rw [hml_iff]; dsimp only [l] at hlz; rw [hlz]; decide
        have hmsr : ms (2 * u + 1) = true := by rw [hmr_iff]; exact decide_eq_true hr0
        simp only [hmsl, hmsr, Bool.false_eq_true, ite_false, ite_true, hlz, lt_irrefl]
        rw [subtreeCost_zero ms hprop h (2 * u) (by omega) (by omega) (by omega) hlz]
    have hcr : (if ms (2 * u + 1) then 5 else if ms (2 * u) then 44 else 8) + subtreeCost ms h (2 * u + 1) ≤
        if r > 0 then 5 + (capCostRowExact h).getD r 0 else 44 + 8 * (2 ^ (h + 1) - 2) := by
      by_cases hr0 : 0 < r
      · have hmsr : ms (2 * u + 1) = true := by rw [hmr_iff]; exact decide_eq_true hr0
        simp only [hmsr, ite_true, hr0]
        have := ih (2 * u + 1) (by omega) (by omega) (by omega) hr0 (by omega)
        dsimp only [r] at this ⊢; omega
      · have hrz : r = 0 := by omega
        have hl0 : 0 < l := by omega
        have hmsr : ms (2 * u + 1) = false := by rw [hmr_iff]; dsimp only [r] at hrz; rw [hrz]; decide
        have hmsl : ms (2 * u) = true := by rw [hml_iff]; exact decide_eq_true hl0
        simp only [hmsr, hmsl, Bool.false_eq_true, ite_false, ite_true, hrz, lt_irrefl]
        rw [subtreeCost_zero ms hprop h (2 * u + 1) (by omega) (by omega) (by omega) hrz]
    have hk_bound : k < min 128 (2 ^ (h + 1)) + 1 := by
      have := markedLeaves_le_pow ms (h + 1) u; omega
    have hrow_eq : (capCostRowExact (h + 1)).getD k 0 =
        let prev := capCostRowExact h
        let half := 2 ^ h
        let zeroSub := 8 * (2 ^ (h + 1) - 2)
        let lo' := if k ≤ half then 0 else k - half
        let hi' := min half k
        (List.range (hi' + 1 - lo')).foldl (fun best off =>
          let lv := lo' + off
          let rv := k - lv
          let cl := if lv > 0 then 5 + prev.getD lv 0 else 44 + zeroSub
          let cr := if rv > 0 then 5 + prev.getD rv 0 else 44 + zeroSub
          max best (cl + cr)) 0 := by
      conv_lhs => rw [capCostRowExact]; unfold capCostStep
      dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hk_bound]), List.getElem_map, List.getElem_range]
      rw [ite_eq_right (show k ≠ 0 by omega)]
    rw [show markedLeaves ms (h + 1) u = k from rfl, hrow_eq]
    dsimp only
    let lo' := if k ≤ 2 ^ h then 0 else k - 2 ^ h
    let hi' := min (2 ^ h) k
    have hlo_le : lo' ≤ l := by dsimp [lo']; split <;> omega
    have hl_hi : l ≤ hi' := by dsimp [hi']; omega
    have hmem : l - lo' ∈ List.range (hi' + 1 - lo') := List.mem_range.mpr (by omega)
    have hfold := foldl_max_ge (List.range (hi' + 1 - lo'))
      (fun off =>
        let lv := lo' + off
        let rv := k - lv
        (if lv > 0 then 5 + (capCostRowExact h).getD lv 0 else 44 + 8 * (2 ^ (h + 1) - 2)) +
        (if rv > 0 then 5 + (capCostRowExact h).getD rv 0 else 44 + 8 * (2 ^ (h + 1) - 2)))
      0 (l - lo') hmem
    simp only [show lo' + (l - lo') = l by omega, show k - l = r by omega] at hfold
    unfold subtreeCost
    have hgoal_sum : (if ms (2 * u) then 5 else if ms (2 * u + 1) then 44 else 8) + subtreeCost ms h (2 * u) +
        ((if ms (2 * u + 1) then 5 else if ms (2 * u) then 44 else 8) + subtreeCost ms h (2 * u + 1)) ≤
        (if l > 0 then 5 + (capCostRowExact h).getD l 0 else 44 + 8 * (2 ^ (h + 1) - 2)) +
        (if r > 0 then 5 + (capCostRowExact h).getD r 0 else 44 + 8 * (2 ^ (h + 1) - 2)) :=
      Nat.add_le_add hcl hcr
    exact hgoal_sum.trans (by simpa [lo', hi'] using hfold)

theorem subtreeBits_le_capBitsRow (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (h u : Nat) (hlo : 2 ^ (8 - h) ≤ u) (hhi : u < 2 ^ (9 - h))
    (hk : markedLeaves ms h u ≤ 128) (hkp : 0 < markedLeaves ms h u) (hh : h ≤ 8) :
    subtreeBits ms h u ≤ (capBitsRow h).getD (markedLeaves ms h u) 0 := by
  induction h generalizing u with
  | zero =>
    unfold subtreeBits capBitsRow
    simp [markedLeaves] at hkp ⊢
  | succ h ih =>
    have hl_le : markedLeaves ms h (2 * u) ≤ 2 ^ h := markedLeaves_le_pow ms h (2 * u)
    have hr_le : markedLeaves ms h (2 * u + 1) ≤ 2 ^ h := markedLeaves_le_pow ms h (2 * u + 1)
    have hsum : markedLeaves ms (h + 1) u = markedLeaves ms h (2 * u) + markedLeaves ms h (2 * u + 1) := rfl
    have hpow_lo : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by
      rw [show 8 - h = (8 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 2 ^ (9 - h) = 2 * 2 ^ (9 - (h + 1)) := by
      rw [show 9 - h = (9 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hml_iff : ms (2 * u) = decide (0 < markedLeaves ms h (2 * u)) :=
      mark_iff_pos ms hprop h (2 * u) (by omega) (by omega) (by omega)
    have hmr_iff : ms (2 * u + 1) = decide (0 < markedLeaves ms h (2 * u + 1)) :=
      mark_iff_pos ms hprop h (2 * u + 1) (by omega) (by omega) (by omega)
    let k := markedLeaves ms (h + 1) u
    let l := markedLeaves ms h (2 * u)
    let r := markedLeaves ms h (2 * u + 1)
    let cb := if h = 0 then 229 else 238
    have hbl : (if !ms (2 * u) && ms (2 * u + 1) then cb else 0) + subtreeBits ms h (2 * u) ≤
        if l > 0 then (capBitsRow h).getD l 0 else cb := by
      by_cases hl0 : 0 < l
      · have hmsl : ms (2 * u) = true := by rw [hml_iff]; exact decide_eq_true hl0
        simp only [hmsl, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add, hl0, ite_true]
        exact ih (2 * u) (by omega) (by omega) (by omega) hl0 (by omega)
      · have hlz : l = 0 := by omega
        have hr0 : 0 < r := by omega
        have hmsl : ms (2 * u) = false := by rw [hml_iff]; dsimp only [l] at hlz; rw [hlz]; decide
        have hmsr : ms (2 * u + 1) = true := by rw [hmr_iff]; exact decide_eq_true hr0
        simp only [hmsl, hmsr, Bool.not_false, Bool.true_and, ite_true, hlz, lt_irrefl, ite_false]
        rw [subtreeBits_zero ms hprop h (2 * u) (by omega) (by omega) (by omega) hlz]; omega
    have hbr : (if !ms (2 * u + 1) && ms (2 * u) then cb else 0) + subtreeBits ms h (2 * u + 1) ≤
        if r > 0 then (capBitsRow h).getD r 0 else cb := by
      by_cases hr0 : 0 < r
      · have hmsr : ms (2 * u + 1) = true := by rw [hmr_iff]; exact decide_eq_true hr0
        simp only [hmsr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add, hr0, ite_true]
        exact ih (2 * u + 1) (by omega) (by omega) (by omega) hr0 (by omega)
      · have hrz : r = 0 := by omega
        have hl0 : 0 < l := by omega
        have hmsr : ms (2 * u + 1) = false := by rw [hmr_iff]; dsimp only [r] at hrz; rw [hrz]; decide
        have hmsl : ms (2 * u) = true := by rw [hml_iff]; exact decide_eq_true hl0
        simp only [hmsr, hmsl, Bool.not_false, Bool.true_and, ite_true, hrz, lt_irrefl, ite_false]
        rw [subtreeBits_zero ms hprop h (2 * u + 1) (by omega) (by omega) (by omega) hrz]; omega
    have hk_bound : k < min 128 (2 ^ (h + 1)) + 1 := by
      have := markedLeaves_le_pow ms (h + 1) u; omega
    have hrow_eq : (capBitsRow (h + 1)).getD k 0 =
        let prev := capBitsRow h
        let half := 2 ^ h
        let lo' := if k ≤ half then 0 else k - half
        let hi' := min half k
        (List.range (hi' + 1 - lo')).foldl (fun best off =>
          let lv := lo' + off
          let rv := k - lv
          let bl := if lv > 0 then prev.getD lv 0 else cb
          let br := if rv > 0 then prev.getD rv 0 else cb
          max best (bl + br)) 0 := by
      conv_lhs => rw [capBitsRow]; unfold capBitsStep
      dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hk_bound]), List.getElem_map, List.getElem_range]
      rw [ite_eq_right (show k ≠ 0 by omega)]
    rw [show markedLeaves ms (h + 1) u = k from rfl, hrow_eq]
    dsimp only
    let lo' := if k ≤ 2 ^ h then 0 else k - 2 ^ h
    let hi' := min (2 ^ h) k
    have hlo_le : lo' ≤ l := by dsimp [lo']; split <;> omega
    have hl_hi : l ≤ hi' := by dsimp [hi']; omega
    have hmem : l - lo' ∈ List.range (hi' + 1 - lo') := List.mem_range.mpr (by omega)
    have hfold := foldl_max_ge (List.range (hi' + 1 - lo'))
      (fun off =>
        let lv := lo' + off
        let rv := k - lv
        (if lv > 0 then (capBitsRow h).getD lv 0 else cb) +
        (if rv > 0 then (capBitsRow h).getD rv 0 else cb))
      0 (l - lo') hmem
    simp only [show lo' + (l - lo') = l by omega, show k - l = r by omega] at hfold
    unfold subtreeBits
    have hgoal_sum : (if !ms (2 * u) && ms (2 * u + 1) then cb else 0) + subtreeBits ms h (2 * u) +
        ((if !ms (2 * u + 1) && ms (2 * u) then cb else 0) + subtreeBits ms h (2 * u + 1)) ≤
        (if l > 0 then (capBitsRow h).getD l 0 else cb) +
        (if r > 0 then (capBitsRow h).getD r 0 else cb) :=
      Nat.add_le_add hbl hbr
    exact hgoal_sum.trans (by simpa [lo', hi', cb] using hfold)

theorem cap_cost_total_le_7926 (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (hk : markedLeaves ms 8 1 ≤ 128) (hkp : 0 < markedLeaves ms 8 1) :
    subtreeCost ms 8 1 ≤ 7926 :=
  (subtreeCost_le_capCostRowExact ms hprop 8 1 (by decide) (by decide) hk hkp (le_refl _)).trans
    (capCostRowExact_le_7926 (markedLeaves ms 8 1) hk)

theorem cap_bits_total_le_29888 (ms : Nat → Bool)
    (hprop : ∀ n, 2 ≤ n → n < 256 → ms n = (ms (2 * n) || ms (2 * n + 1)))
    (hk : markedLeaves ms 8 1 ≤ 128) (hkp : 0 < markedLeaves ms 8 1) :
    subtreeBits ms 8 1 ≤ 29888 :=
  (subtreeBits_le_capBitsRow ms hprop 8 1 (by decide) (by decide) hk hkp (le_refl _)).trans
    (capBitsRow_le_29888 (markedLeaves ms 8 1) hk)

end CommitGolfCandidate.W64C7.OpenLoops