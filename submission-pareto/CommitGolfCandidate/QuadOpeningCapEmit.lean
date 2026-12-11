import CommitGolfCandidate.QuadOpeningAlign
import CommitGolfCandidate.QuadOpeningChain
import CommitGolfCandidate.QuadOpeningCapSubtree

/-! # The cap walk

Semantics of the cap cursor laid out in `QuadOpeningCapCursor`: the lookup copies, the
leaf-pair handler, emission through the per-class 30-byte blocks and the climb, and the
recursive walk that emits the cap frontier in left-to-right order. -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 4096
open CommitGolf CommitGolf.Riscv CommitGolfCandidate TwoPermutationPrototype.Sampling RiscvZkvm.Rv64
open QOpening (CapSpan markBase markWord capDigestAddress cap_digest_bounds proofBase trapdoorBase
  cap_span_node cap_span_children cap_span_is_internal cap_span_height cap_frontier_nodes_small
  nat_address_injective)

attribute [local simp] QOpening.getReg_setReg

@[local simp] private theorem e_pc_setPC (s : MachineState) (pc : Word) : (s.setPC pc).pc = pc := rfl
@[local simp] private theorem e_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl
@[local simp] private theorem e_mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl
@[local simp] private theorem e_mem_setPC (s : MachineState) (w : Word) : (s.setPC w).mem = s.mem := rfl

theorem ByteCopy.move {before after before' after' : MachineState} {source dest count : Nat}
    (copy : ByteCopy before after source dest count) (start : before'.mem = before.mem)
    (finish : after'.mem = after.mem) :
    ByteCopy before' after' source dest count := by
  constructor
  · intro i inside
    simpa only [MachineState.getByte, MachineState.getMem, start, finish] using copy.copied i inside
  · intro address outside
    simpa only [MachineState.getByte, MachineState.getMem, start, finish] using copy.frame address outside

/-! ### Single steps and code facts -/

theorem one_step {s : MachineState} {w : Nat} {i : Instr} (bounded : w < 3524)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) (code : CodeAt w i) (kind : stepKind i = true)
    (valid : memoryArgumentsValid s i = true) : RunsOpeningBlock s (execInstrBr s i) 1 :=
  run_step s w i bounded pc code kind valid

theorem next_pc (s : MachineState) (w : Nat) (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) :
    s.pc + 4 = BitVec.ofNat 64 (4096+4*(w+1)) := by
  rw [pc]; exact ofNat_four w

@[local simp] theorem word_four (a : Nat) :
    BitVec.ofNat 64 (4096+4*a) + 4#64 = BitVec.ofNat 64 (4096+4*(a+1)) := ofNat_four a

theorem code_of {w : Nat} {i j : Instr} (code : CodeAt w i) (same : i = j) : CodeAt w j := same ▸ code

/-- A step writing `value` into `rd`, falling through. -/
theorem step_set {s : MachineState} {w : Nat} {i : Instr} (rd : Reg) (value : Word) (bounded : w < 3524)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) (code : CodeAt w i) (kind : stepKind i = true)
    (valid : memoryArgumentsValid s i = true)
    (effect : execInstrBr s i = (s.setReg rd value).setPC (s.pc + 4)) (nonzero : rd ≠ .x0) :
    ∃ t, RunsOpeningBlock s t 1 ∧ t.pc = BitVec.ofNat 64 (4096+4*(w+1)) ∧ t.mem = s.mem ∧
      t.getReg rd = value ∧ ∀ r, r ≠ rd → t.getReg r = s.getReg r := by
  refine ⟨_, one_step bounded pc code kind valid, ?_, ?_, ?_, ?_⟩ <;> rw [effect]
  · simp [pc]
  · simp
  · simp [MachineState.getReg_setReg_eq nonzero]
  · intro r ne
    simp [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

/-- A conditional branch. -/
theorem step_branch {s : MachineState} {w : Nat} {i : Instr} (taken : Bool) (offset : BitVec 13)
    (bounded : w < 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) (code : CodeAt w i)
    (kind : stepKind i = true) (valid : memoryArgumentsValid s i = true)
    (effect : execInstrBr s i = if taken then s.setPC (s.pc + signExtend13 offset) else s.setPC (s.pc + 4)) :
    ∃ t, RunsOpeningBlock s t 1 ∧
      t.pc = (if taken then BitVec.ofNat 64 (4096+4*w) + signExtend13 offset else BitVec.ofNat 64 (4096+4*(w+1))) ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  refine ⟨_, one_step bounded pc code kind valid, ?_, ?_, ?_⟩ <;> rw [effect]
  · cases taken <;> simp [pc]
  · cases taken <;> simp
  · intro r; cases taken <;> simp

theorem beq_effect (s : MachineState) (a b : Reg) (offset : BitVec 13) :
    execInstrBr s (.BEQ a b offset) =
      if decide (s.getReg a = s.getReg b) then s.setPC (s.pc + signExtend13 offset) else s.setPC (s.pc + 4) := by
  simp only [execInstrBr, beq_iff_eq]; split <;> simp_all

theorem bne_effect (s : MachineState) (a b : Reg) (offset : BitVec 13) :
    execInstrBr s (.BNE a b offset) =
      if !decide (s.getReg a = s.getReg b) then s.setPC (s.pc + signExtend13 offset) else s.setPC (s.pc + 4) := by
  simp only [execInstrBr, bne_iff_ne]; split <;> simp_all

theorem bltu_effect (s : MachineState) (a b : Reg) (offset : BitVec 13) :
    execInstrBr s (.BLTU a b offset) =
      if BitVec.ult (s.getReg a) (s.getReg b) then s.setPC (s.pc + signExtend13 offset) else s.setPC (s.pc + 4) := by
  simp only [execInstrBr]

theorem bgeu_effect (s : MachineState) (a b : Reg) (offset : BitVec 13) :
    execInstrBr s (.BGEU a b offset) =
      if !BitVec.ult (s.getReg a) (s.getReg b) then s.setPC (s.pc + signExtend13 offset) else s.setPC (s.pc + 4) := by
  simp only [execInstrBr]; split <;> simp_all

/-- `jal x0`. -/
theorem step_jump {s : MachineState} {w : Nat} (offset : BitVec 21) (bounded : w < 3524)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) (code : CodeAt w (.JAL .x0 offset)) :
    ∃ t, RunsOpeningBlock s t 1 ∧ t.pc = BitVec.ofNat 64 (4096+4*w) + signExtend21 offset ∧
      t.mem = s.mem ∧ ∀ r, t.getReg r = s.getReg r := by
  refine ⟨_, one_step bounded pc code rfl rfl, ?_, ?_, ?_⟩
  · simp [execInstrBr, pc]
  · simp [execInstrBr]
  · intro r; simp [execInstrBr]

/-- `jalr rd,offset(rs)`. -/
theorem step_link {s : MachineState} {w : Nat} (rd rs : Reg) (offset : BitVec 12) (bounded : w < 3524)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w)) (code : CodeAt w (.JALR rd rs offset)) :
    ∃ t, RunsOpeningBlock s t 1 ∧ t.pc = (s.getReg rs + signExtend12 offset) &&& ~~~1#64 ∧
      t.mem = s.mem ∧ (rd ≠ .x0 → t.getReg rd = BitVec.ofNat 64 (4096+4*(w+1))) ∧
      ∀ r, r ≠ rd → t.getReg r = s.getReg r := by
  refine ⟨_, one_step bounded pc code rfl rfl, ?_, ?_, ?_, ?_⟩
  · simp [execInstrBr]
  · simp [execInstrBr]
  · intro nonzero
    simp [execInstrBr, MachineState.getReg_setReg_eq nonzero, pc]
  · intro r ne
    simp [execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

theorem chain_at (k : Nat) (hk : k < 9) (i : Nat) (hi : i < 4) :
    CodeAt (chainWord k + i) ((visitCode k)[i]?.getD .EBREAK) := chain_code ⟨k, hk⟩ ⟨i, hi⟩

theorem emit_at (k : Nat) (hk : k < 9) (i : Nat) (hi : i < 3) :
    CodeAt (emitWord k + i) (emitCode[i]?.getD .EBREAK) := emit_code ⟨k, hk⟩ ⟨i, hi⟩

theorem pair_at (k : Nat) (hk : k < 9) (i : Nat) (hi : i < 9) :
    CodeAt (pairWord k + i) ((pairCode k)[i]?.getD .EBREAK) := pair_code ⟨k, hk⟩ ⟨i, hi⟩

theorem shift_at (i : Nat) (hi : i < 5) : CodeAt (shiftWord + i) (shiftCode[i]?.getD .EBREAK) :=
  shift_code ⟨i, hi⟩

set_option maxRecDepth 100000 in
theorem chain_targets : ∀ k : Fin 9,
    BitVec.ofNat 64 (4096+4*(chainWord k.val+1)) + signExtend13 (off13 (chainWord k.val+1) (emitWord k.val)) =
      BitVec.ofNat 64 (4096+4*emitWord k.val) ∧
    BitVec.ofNat 64 (4096+4*(chainWord k.val+3)) + signExtend13 (off13 (chainWord k.val+3) (pairWord k.val)) =
      BitVec.ofNat 64 (4096+4*pairWord k.val) ∧
    emitWord k.val + 3 = finWord k.val ∧ emitWord k.val + 3 < 3524 ∧ pairWord k.val + 9 < 3524 ∧
    chainWord k.val + 4 < 3524 := by
  decide

set_option maxRecDepth 100000 in
theorem pair_targets : ∀ k : Fin 9,
    BitVec.ofNat 64 (4096+4*(pairWord k.val+1)) + signExtend13 16 = BitVec.ofNat 64 (4096+4*(pairWord k.val+5)) ∧
    BitVec.ofNat 64 (4096+4*(pairWord k.val+2)) + signExtend13 16 = BitVec.ofNat 64 (4096+4*(pairWord k.val+6)) ∧
    BitVec.ofNat 64 (4096+4*(pairWord k.val+4)) + signExtend21 (off21 (pairWord k.val+4) (finWord k.val)) =
      BitVec.ofNat 64 (4096+4*finWord k.val) ∧
    BitVec.ofNat 64 (4096+4*(pairWord k.val+8)) + signExtend21 (off21 (pairWord k.val+8) (emitWord k.val+1)) =
      BitVec.ofNat 64 (4096+4*(emitWord k.val+1)) := by
  decide

theorem shift_targets :
    BitVec.ofNat 64 (4096+4*(shiftWord+2)) + signExtend13 (off13 765 763) = BitVec.ofNat 64 (4096+4*shiftWord) ∧
    BitVec.ofNat 64 (4096+4*(shiftWord+3)) + signExtend13 (off13 766 1338) = BitVec.ofNat 64 (4096+4*rightWord) ∧
    BitVec.ofNat 64 (4096+4*(shiftWord+4)) + signExtend21 (off21 767 769) = BitVec.ofNat 64 (4096+4*exitWord) := by
  decide

set_option maxRecDepth 100000 in
theorem block_facts : ∀ t : Fin 4,
    (BitVec.ofNat 64 (capTable+128*(2*t.val)) + signExtend12 0) &&& ~~~1#64 =
      BitVec.ofNat 64 (4096+4*blockWord' t.val) ∧
    BitVec.ofNat 64 (capTable+128*(2*t.val)) + signExtend12 (blockStep t.val) =
      BitVec.ofNat 64 (capTable+128*((2*t.val+6)%8)) := by
  decide

set_option maxRecDepth 100000 in
theorem return_facts : ∀ k : Fin 9,
    (BitVec.ofNat 64 (4096+4*(emitWord k.val+3)) + signExtend12 0) &&& ~~~1#64 =
      BitVec.ofNat 64 (4096+4*(emitWord k.val+3)) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block_body : ∀ t : Fin 4, BodyAt (blockWord' t.val) false (2*t.val) := by
  decide

/-! ### Marks -/

theorem mark_word_of (groups : List Nat) (node height : Nat) (span : CapSpan node height) :
    markWord groups node = BitVec.ofNat 64 (capIsMarked groups node height).toNat := by
  rw [markWord, cap_span_height node height span]

theorem lookup_address (s : MachineState) (node : Nat) (word : s.getReg .x6 = BitVec.ofNat 64 node) :
    s.getReg .x6 + signExtend12 2040 = BitVec.ofNat 64 (markBase + node) := by
  rw [word, show signExtend12 (2040 : BitVec 12) = BitVec.ofNat 64 2040 from rfl, ← BitVec.ofNat_add]
  unfold markBase
  congr 1
  omega

/-! ### The lookup -/

/-- The 2-cycle lookup: unmarked nodes branch to their emission site, marked ones continue. -/
theorem walk_lookup (k : Nat) (hk : k < 9) (groups : List Nat) (s : MachineState) (node height dest : Nat)
    (span : CapSpan node (height+1)) (position : CapPosition groups s node dest) (pc : s.pc = chainPC k) :
    ∃ b, RunsOpeningBlock s b 2 ∧
      b.pc = BitVec.ofNat 64 (4096+4*(if capIsMarked groups node (height+1) then chainWord k+2 else emitWord k)) ∧
      b.mem = s.mem ∧ (∀ r, r ≠ .x28 → b.getReg r = s.getReg r) := by
  have ⟨positive, bounded⟩ := cap_span_node node (height+1) span
  have address := lookup_address s node position.nodeWord
  have facts := chain_targets ⟨k, hk⟩
  simp only [Fin.val_mk] at facts
  have valid : memoryArgumentsValid s (.LBU .x28 .x6 2040) = true := by
    simp only [memoryArgumentsValid, memAccess, address]
    exact mark_access_valid node bounded
  have value := position.context.markValue node positive bounded
  rw [mark_word_of groups node (height+1) span] at value
  obtain ⟨a, run1, aPC, aMem, a28, aRegs⟩ := step_set (w := chainWord k) .x28
    ((s.getByte (s.getReg .x6 + signExtend12 2040)).zeroExtend 64) (by omega) pc
    (code_of (chain_at k hk 0 (by decide)) rfl) rfl valid rfl (by decide)
  rw [address] at a28
  change machineMarks s node = _ at value
  rw [show machineMarks s node = (s.getByte (BitVec.ofNat 64 (markBase+node))).zeroExtend 64 from rfl] at value
  rw [value] at a28
  obtain ⟨b, run2, bPC, bMem, bRegs⟩ := step_branch (decide (a.getReg .x28 = a.getReg .x0))
    (off13 (chainWord k+1) (emitWord k)) (by omega) aPC (code_of (chain_at k hk 1 (by decide)) rfl) rfl rfl
    (beq_effect a .x28 .x0 _)
  refine ⟨b, run1.next run2, ?_, bMem.trans aMem, fun r ne => (bRegs r).trans (aRegs r ne)⟩
  rw [bPC, a28, e_zero]
  cases capIsMarked groups node (height+1)
  · simp [facts.1]
  · simp only [Bool.toNat_true, ite_true]
    rw [if_neg (by decide)]

/-- A marked node: shift to the left child; height one goes to the pair handler, higher nodes fall
into the next lookup copy. -/
theorem walk_dispatch (k : Nat) (hk : k < 9) (s : MachineState) (node height : Nat)
    (span : CapSpan node (height+1)) (word : s.getReg .x6 = BitVec.ofNat 64 node)
    (leaves : s.getReg .x27 = 256#64) (pc : s.pc = BitVec.ofNat 64 (4096+4*(chainWord k+2))) :
    ∃ d, RunsOpeningBlock s d 2 ∧
      d.pc = BitVec.ofNat 64 (4096+4*(if height = 0 then pairWord k else chainWord (k+1))) ∧
      d.getReg .x6 = BitVec.ofNat 64 (2*node) ∧ d.mem = s.mem ∧
      (∀ r, r ≠ .x6 → d.getReg r = s.getReg r) := by
  have facts := chain_targets ⟨k, hk⟩
  simp only [Fin.val_mk] at facts
  have internal := cap_span_is_internal node height span
  obtain ⟨c, run1, cPC, cMem, c6, cRegs⟩ := step_set (w := chainWord k+2) .x6 (s.getReg .x6 <<< (1 : BitVec 6).toNat)
    (by omega) pc (code_of (chain_at k hk 2 (by decide)) rfl) rfl rfl rfl (by decide)
  have double : c.getReg .x6 = BitVec.ofNat 64 (2*node) := by
    rw [c6, word, BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 node * BitVec.ofNat 64 2 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have c27 : c.getReg .x27 = 256#64 := (cRegs .x27 (by decide)).trans leaves
  have compare : BitVec.ult (c.getReg .x6) (c.getReg .x27) = decide (height ≠ 0) := by
    rw [double, c27, BitVec.ult_eq_decide]
    have span2 := span.start
    have span3 := span.finish
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 2*node < 2^64)]
    rcases height with _ | height
    · simp at span2 ⊢
      change 256 ≤ 2*node
      omega
    · have pow : 4 ≤ 2^(height+1+1) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        have : 1 ≤ 2^height := Nat.one_le_two_pow
        omega
      have := Nat.mul_le_mul_left (node+1) pow
      simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, decide_eq_true_eq]
      change 2*node < 256
      omega
  obtain ⟨d, run2, dPC, dMem, dRegs⟩ := step_branch (!BitVec.ult (c.getReg .x6) (c.getReg .x27))
    (off13 (chainWord k+3) (pairWord k)) (by omega) cPC (code_of (chain_at k hk 3 (by decide)) rfl) rfl rfl
    (bgeu_effect c .x6 .x27 _)
  refine ⟨d, run1.next run2, ?_, (dRegs .x6).trans double, dMem.trans cMem,
    fun r ne => (dRegs r).trans (cRegs r ne)⟩
  rw [dPC, compare]
  rcases height with _ | height
  · simp [facts.2.1]
  · simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false]
    congr 2

/-! ### Reading a leaf pair -/

theorem half_bytes (D : Word) (j : Nat) (hj : j < 4) :
    (extractHalfword D j).zeroExtend 64 =
      (extractByte D (2*j)).zeroExtend 64 ||| ((extractByte D (2*j+1)).zeroExtend 64 <<< 8) := by
  unfold extractHalfword extractByte
  ext i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or]
  by_cases low : i < 8
  · simp [low, show i < 16 by omega]
    congr 1; omega
  · by_cases mid : i < 16
    · simp [low, mid, show i - 8 < 8 by omega]
      congr 1; omega
    · simp [low, mid]
      intro _; omega

theorem pair_read (groups : List Nat) (s : MachineState) (node : Nat) (context : CapContext groups s)
    (span : CapSpan node 1) (word : s.getReg .x6 = BitVec.ofNat 64 (2*node)) :
    (s.getHalfword (s.getReg .x6 + signExtend12 2040)).zeroExtend 64 =
      BitVec.ofNat 64 (capIsMarked groups (2*node) 0).toNat |||
        (BitVec.ofNat 64 (capIsMarked groups (2*node+1) 0).toNat <<< 8) := by
  have ⟨ls, rs⟩ := cap_span_children node 0 span
  have ⟨lp, lb⟩ := cap_span_node (2*node) 0 ls
  have ⟨rp, rb⟩ := cap_span_node (2*node+1) 0 rs
  rw [lookup_address s (2*node) word]
  unfold MachineState.getHalfword
  rw [mark_align (2*node) (by omega), mark_offset, half_bytes _ _ (by omega)]
  have e1 : 2*((2*node)%8/2) = (2*node)%8 := by omega
  have e2 : (2*node)%8+1 = (2*node+1)%8 := by omega
  have same : markDword (2*node+1) = markDword (2*node) := by unfold markDword; omega
  rw [e1, e2, ← machine_marks_dword s (2*node) (by omega), ← same,
    ← machine_marks_dword s (2*node+1) (by omega), context.markValue _ lp lb, context.markValue _ rp rb,
    mark_word_of groups _ 0 ls, mark_word_of groups _ 0 rs]

theorem cost30d_body (dest : Nat) : cost30d dest = bodyCost false dest + 2 := by
  unfold cost30d bodyCost; split_ifs <;> simp_all

theorem cap_shift_five (n : Nat) (small : n < 512) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32*n) := by
  rw [show (5 : BitVec 6).toNat = 5 from rfl, BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 n * BitVec.ofNat 64 32 = _
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem half_word (n : Nat) (small : 2*n+1 < 512) :
    BitVec.ofNat 64 (2*n) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 n ∧
    BitVec.ofNat 64 (2*n+1) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 n := by
  rw [show (1 : BitVec 6).toNat = 1 from rfl]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 2*n < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)]
    omega
  · exact parent_word n small

theorem context_after {groups : List Nat} {s t : MachineState} {dest : Nat}
    (context : CapContext groups s)
    (regs : ∀ r, r ∈ ([.x25, .x26, .x27, .x20] : List Reg) → t.getReg r = s.getReg r)
    (below : ∀ q : Word, q.toNat < dest - dest % 8 → t.getMem q = s.getMem q)
    (separate : proofBase ≤ dest) : CapContext groups t := by
  apply context.of_dwords regs
  intro n inside
  apply below
  have small := mark_dword_before_trapdoor n inside
  have heap : trapdoorBase ≤ proofBase := by decide
  have align : proofBase % 8 = 0 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold markDword markBase; omega)]
  omega

/-! ### Emission -/

/-- From `EMIT_k + 1` with `x7 = 32·leaf`: the source address, the jump into the destination's
emission block, the 30-byte body, the block tail and the return to the finishing code. -/
theorem emit_from_add (k : Nat) (hk : k < 9) (s : MachineState) (leaf dest : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*(emitWord k+1)))
    (source : s.getReg .x7 = BitVec.ofNat 64 (32*leaf))
    (heap : s.getReg .x25 = BitVec.ofNat 64 trapdoorBase)
    (target : s.getReg .x21 = BitVec.ofNat 64 dest)
    (path : s.getReg .x14 = BitVec.ofNat 64 (capPath dest))
    (bounded : leaf < 512) (separate : proofBase ≤ dest) (even : dest % 2 = 0) (fits : dest+30 ≤ MEMORY_BYTES) :
    ∃ t, RunsOpeningBlock s t (3 + cost30d dest) ∧ t.pc = BitVec.ofNat 64 (4096+4*finWord k) ∧
      t.getReg .x21 = BitVec.ofNat 64 (dest+30) ∧ t.getReg .x14 = BitVec.ofNat 64 (capPath (dest+30)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x21 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      ByteCopy s t (capDigestAddress leaf) dest 30 ∧
      (∀ q : Word, q.toNat < dest - dest % 8 → t.getMem q = s.getMem q) := by
  have facts := chain_targets ⟨k, hk⟩
  simp only [Fin.val_mk] at facts
  obtain ⟨t, ht⟩ : ∃ t, t = dest % 8 / 2 := ⟨_, rfl⟩
  have tlt : t < 4 := by omega
  have cls : dest % 8 = 2*t := by omega
  have blocks := block_facts ⟨t, tlt⟩
  have body := block_body ⟨t, tlt⟩
  have returns := return_facts ⟨k, hk⟩
  simp only [Fin.val_mk] at blocks body returns
  have tailCode := fun (i : Nat) (hi : i < 3) => block_tail_code ⟨t, tlt⟩ ⟨i, hi⟩
  simp only [Fin.val_mk] at tailCode
  have bc : bodyCost false dest = (if t = 0 then 10 else if t = 2 then 16 else if t = 1 then 19 else 16) := by
    unfold bodyCost
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, cls]
  -- add x7,x25,x7
  obtain ⟨a, run1, aPC, aMem, a7, aRegs⟩ := step_set (w := emitWord k+1) .x7 (s.getReg .x25 + s.getReg .x7)
    (by omega) pc (code_of (emit_at k hk 1 (by decide)) rfl) rfl rfl rfl (by decide)
  have src : a.getReg .x7 = BitVec.ofNat 64 (capDigestAddress leaf) := by
    rw [a7, heap, source, ← BitVec.ofNat_add]; rfl
  -- jalr x10,0(x14)
  obtain ⟨b, run2, bPC, bMem, b10, bRegs⟩ := step_link (w := emitWord k+2) .x10 .x14 0 (by omega) aPC
    (code_of (emit_at k hk 2 (by decide)) rfl)
  have bAt : b.pc = BitVec.ofNat 64 (4096+4*blockWord' t) := by
    rw [bPC, aRegs .x14 (by decide), path]; unfold capPath; rw [cls]; exact blocks.1
  -- the body
  have sa : capDigestAddress leaf % 8 = 0 := (cap_digest_bounds leaf bounded).1
  have apart : capDigestAddress leaf + 30 ≤ dest := by have := (cap_digest_bounds leaf bounded).2; omega
  have fit : dest < 2^64 := by unfold MEMORY_BYTES at fits; omega
  have bodyFits : blockWord' t + bodyCost false dest ≤ 3524 := by rw [bc]; unfold blockWord'; split_ifs <;> omega
  have b21 : b.getReg .x21 = BitVec.ofNat 64 dest :=
    (bRegs .x21 (by decide)).trans ((aRegs .x21 (by decide)).trans target)
  obtain ⟨cRun, cPC, cPost⟩ := body_done false (blockWord' t) b (capDigestAddress leaf) dest bodyFits bAt
    ((bRegs .x7 (by decide)).trans src) b21 sa even fit (by rw [cls]; exact body)
    (by simpa [bodySize] using apart) (by simpa [bodySize] using fits)
  generalize bodyState false b = c at cRun cPC cPost
  have w2 : blockWord' t + bodyCost false dest + 3 ≤ 3524 := by rw [bc]; unfold blockWord'; split_ifs <;> omega
  -- addi x21,x21,30
  obtain ⟨d, run4, dPC, dMem, d21, dRegs⟩ := step_set (w := blockWord' t + bodyCost false dest) .x21
    (c.getReg .x21 + signExtend12 30) (by omega) cPC (code_of (by rw [bc]; exact tailCode 0 (by decide)) rfl)
    rfl rfl rfl (by decide)
  -- addi x14,x14,step
  obtain ⟨e, run5, ePC, eMem, e14, eRegs⟩ := step_set (w := blockWord' t + bodyCost false dest + 1) .x14
    (d.getReg .x14 + signExtend12 (blockStep t)) (by omega) dPC
    (code_of (by rw [bc]; exact tailCode 1 (by decide)) rfl) rfl rfl rfl (by decide)
  -- jalr x0,0(x10)
  obtain ⟨f, run6, fPC, fMem, _, fRegs⟩ := step_link (w := blockWord' t + bodyCost false dest + 2) .x0 .x10 0
    (by omega) ePC (code_of (by rw [bc]; exact tailCode 2 (by decide)) rfl)
  have keep (r : Reg) (a7 : r ≠ .x7) (a10 : r ≠ .x10) (a11 : r ≠ .x11) (a14 : r ≠ .x14) (a21 : r ≠ .x21)
      (a31 : r ≠ .x31) : f.getReg r = s.getReg r := by
    by_cases zero : r = .x0
    · subst r; rfl
    rw [fRegs r zero, eRegs r a14, dRegs r a21, cPost.regs r a31 a11, bRegs r a10, aRegs r a7]
  have c10 : c.getReg .x10 = BitVec.ofNat 64 (4096+4*(emitWord k+3)) := by
    rw [cPost.regs .x10 (by decide) (by decide), b10 (by decide)]
  have c14 : c.getReg .x14 = BitVec.ofNat 64 (capTable+128*(2*t)) := by
    rw [cPost.regs .x14 (by decide) (by decide), bRegs .x14 (by decide), aRegs .x14 (by decide), path]
    unfold capPath; rw [cls]
  refine ⟨f, ?_, ?_, ?_, ?_, keep, ?_, ?_⟩
  · have total := ((((run1.next run2).next cRun).next run4).next run5).next run6
    rw [cost30d_body]
    convert total using 1
    simp [bodySize]; omega
  · rw [fPC, eRegs .x10 (by decide), dRegs .x10 (by decide), c10, returns, facts.2.2.1]
  · rw [fRegs .x21 (by decide), eRegs .x21 (by decide), d21, cPost.regs .x21 (by decide) (by decide), b21]
    rw [show signExtend12 (30 : BitVec 12) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_add]
  · rw [fRegs .x14 (by decide), e14, dRegs .x14 (by decide), c14, blocks.2]
    unfold capPath
    congr 2
    omega
  · have copy : ByteCopy b c (capDigestAddress leaf) dest 30 := by simpa [bodySize] using cPost.bytes
    exact copy.move (bMem.trans aMem).symm (fMem.trans (eMem.trans dMem))
  · intro q low
    have m : f.mem = c.mem := fMem.trans (eMem.trans dMem)
    rw [getMem_congr m, cPost.below q low, getMem_congr (bMem.trans aMem)]

/-- From `EMIT_k` with the node in `x6`: `slli x7,x6,5` and the emission. -/
theorem emit_node (k : Nat) (hk : k < 9) (s : MachineState) (node dest : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*emitWord k))
    (word : s.getReg .x6 = BitVec.ofNat 64 node)
    (heap : s.getReg .x25 = BitVec.ofNat 64 trapdoorBase)
    (target : s.getReg .x21 = BitVec.ofNat 64 dest)
    (path : s.getReg .x14 = BitVec.ofNat 64 (capPath dest))
    (bounded : node < 512) (separate : proofBase ≤ dest) (even : dest % 2 = 0) (fits : dest+30 ≤ MEMORY_BYTES) :
    ∃ t, RunsOpeningBlock s t (4 + cost30d dest) ∧ t.pc = BitVec.ofNat 64 (4096+4*finWord k) ∧
      t.getReg .x21 = BitVec.ofNat 64 (dest+30) ∧ t.getReg .x14 = BitVec.ofNat 64 (capPath (dest+30)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x21 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      ByteCopy s t (capDigestAddress node) dest 30 ∧
      (∀ q : Word, q.toNat < dest - dest % 8 → t.getMem q = s.getMem q) := by
  have facts := chain_targets ⟨k, hk⟩
  simp only [Fin.val_mk] at facts
  obtain ⟨a, run1, aPC, aMem, a7, aRegs⟩ := step_set (w := emitWord k) .x7 (s.getReg .x6 <<< (5 : BitVec 6).toNat)
    (by omega) pc (code_of (emit_at k hk 0 (by decide)) rfl) rfl rfl rfl (by decide)
  rw [word, cap_shift_five node bounded] at a7
  obtain ⟨t, run, tPC, t21, t14, tRegs, copy, below⟩ := emit_from_add k hk a node dest aPC a7
    ((aRegs .x25 (by decide)).trans heap) ((aRegs .x21 (by decide)).trans target)
    ((aRegs .x14 (by decide)).trans path) bounded separate even fits
  refine ⟨t, ?_, tPC, t21, t14, ?_, copy.move aMem.symm rfl, ?_⟩
  · have total := run1.next run
    convert total using 1
    omega
  · intro r a b c d e f
    rw [tRegs r a b c d e f, aRegs r a]
  · intro q low
    rw [below q low, getMem_congr aMem]

/-! ### Leaf pairs -/

theorem pair_frontier_cases (groups : List Nat) (node : Nat) (marked : capIsMarked groups node 1 = true) :
    capFrontierNodes groups node 1 =
      (if capIsMarked groups (2*node) 0 then [] else [2*node]) ++
        (if capIsMarked groups (2*node+1) 0 then [] else [2*node+1]) := by
  rw [frontier_succ, if_pos marked]
  rfl

/-- The leaf-pair handler for a marked node of height one (`x6 = 2·node`). -/
theorem walk_pair (k : Nat) (hk : k < 9) (groups : List Nat) (s : MachineState) (node dest : Nat)
    (span : CapSpan node 1) (marked : capIsMarked groups node 1 = true)
    (context : CapContext groups s) (word : s.getReg .x6 = BitVec.ofNat 64 (2*node))
    (target : s.getReg .x21 = BitVec.ofNat 64 dest) (path : s.getReg .x14 = BitVec.ofNat 64 (capPath dest))
    (pc : s.pc = BitVec.ofNat 64 (4096+4*pairWord k))
    (separate : proofBase ≤ dest) (even : dest % 2 = 0)
    (fits : dest + 30*(capFrontierNodes groups node 1).length ≤ MEMORY_BYTES) :
    ∃ t, RunsOpeningBlock s t
        (if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then 5 else 9 + cost30d dest) ∧
      t.pc = BitVec.ofNat 64 (4096+4*finWord k) ∧
      CapPosition groups t node (dest + 30*(capFrontierNodes groups node 1).length) ∧
      CapWrites s t dest (capFrontierNodes groups node 1) := by
  have facts := chain_targets ⟨k, hk⟩
  have targets := pair_targets ⟨k, hk⟩
  simp only [Fin.val_mk] at facts targets
  have ⟨ls, rs⟩ := cap_span_children node 0 span
  have ⟨lp, lb⟩ := cap_span_node (2*node) 0 ls
  have ⟨rp, rb⟩ := cap_span_node (2*node+1) 0 rs
  have code := fun (i : Nat) (hi : i < 9) => pair_at k hk i hi
  have address := lookup_address s (2*node) word
  have valid : memoryArgumentsValid s (.LHU .x28 .x6 2040) = true := by
    simp only [memoryArgumentsValid, memAccess, address]
    exact access_ok _ 2 (by unfold markBase; omega) (by unfold markBase MEMORY_BYTES; omega)
  obtain ⟨a, run1, aPC, aMem, a28, aRegs⟩ := step_set (w := pairWord k) .x28
    ((s.getHalfword (s.getReg .x6 + signExtend12 2040)).zeroExtend 64) (by omega) pc
    (code_of (code 0 (by decide)) rfl) rfl valid rfl (by decide)
  rw [pair_read groups s node context span word] at a28
  have a27 : a.getReg .x27 = 256#64 := (aRegs .x27 (by decide)).trans context.capLeavesWord
  have a6 : a.getReg .x6 = BitVec.ofNat 64 (2*node) := (aRegs .x6 (by decide)).trans word
  have half := half_word node rb
  -- branch on x28 < 256 (right leaf unmarked)
  obtain ⟨b, run2, bPC, bMem, bRegs⟩ := step_branch (BitVec.ult (a.getReg .x28) (a.getReg .x27)) 16
    (by omega) aPC (code_of (code 1 (by decide)) rfl) rfl rfl (bltu_effect a .x28 .x27 16)
  have m := marked
  rw [cap_marked_children] at m
  have regsAB (r : Reg) (ne : r ≠ .x28) : b.getReg r = s.getReg r := (bRegs r).trans (aRegs r ne)
  -- the final position helper
  have finish (t : MachineState) (frontier : List Nat) (extra : Nat)
      (tPC : t.pc = BitVec.ofNat 64 (4096+4*finWord k)) (t6 : t.getReg .x6 = BitVec.ofNat 64 node)
      (t21 : t.getReg .x21 = BitVec.ofNat 64 (dest+30*extra))
      (t14 : t.getReg .x14 = BitVec.ofNat 64 (capPath (dest+30*extra)))
      (tRegs : ∀ r, r ∈ ([.x25, .x26, .x27, .x20] : List Reg) → t.getReg r = s.getReg r)
      (below : ∀ q : Word, q.toNat < dest - dest % 8 → t.getMem q = s.getMem q)
      (writes : CapWrites s t dest frontier) (shape : capFrontierNodes groups node 1 = frontier)
      (count : frontier.length = extra) (cost : Nat)
      (run : RunsOpeningBlock s t cost)
      (costShape : cost = if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then 5 else 9 + cost30d dest) :
      ∃ t, RunsOpeningBlock s t
          (if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then 5 else 9 + cost30d dest) ∧
        t.pc = BitVec.ofNat 64 (4096+4*finWord k) ∧
        CapPosition groups t node (dest + 30*(capFrontierNodes groups node 1).length) ∧
        CapWrites s t dest (capFrontierNodes groups node 1) := by
    refine ⟨t, costShape ▸ run, tPC, ⟨context_after context tRegs below separate, t6, ?_, ?_⟩, shape ▸ writes⟩
    · rw [shape, count]; exact t21
    · rw [shape, count]; exact t14
  rcases Bool.eq_false_or_eq_true (capIsMarked groups (2*node) 0) with L | L <;>
    rcases Bool.eq_false_or_eq_true (capIsMarked groups (2*node+1) 0) with R | R
  · -- both leaves marked: finish the parent
    have value : a.getReg .x28 = 257#64 := by rw [a28, L, R]; decide
    have bAt : b.pc = BitVec.ofNat 64 (4096+4*(pairWord k+2)) := by rw [bPC, value, a27]; simp
    obtain ⟨c, run3, cPC, cMem, cRegs⟩ := step_branch (decide (b.getReg .x28 = b.getReg .x27)) 16
      (by omega) bAt (code_of (code 2 (by decide)) rfl) rfl rfl (beq_effect b .x28 .x27 16)
    have cAt : c.pc = BitVec.ofNat 64 (4096+4*(pairWord k+3)) := by
      rw [cPC, bRegs, bRegs, value, a27]; simp
    obtain ⟨d, run4, dPC, dMem, d6, dRegs⟩ := step_set (w := pairWord k+3) .x6
      (c.getReg .x6 >>> (1 : BitVec 6).toNat) (by omega) cAt (code_of (code 3 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [cRegs, bRegs, a6, half.1] at d6
    obtain ⟨e, run5, ePC, eMem, eRegs⟩ := step_jump (off21 (pairWord k+4) (finWord k)) (by omega) dPC
      (code_of (code 4 (by decide)) rfl)
    rw [targets.2.2.1] at ePC
    have memE : e.mem = s.mem := eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem)))
    have keep (r : Reg) (a6' : r ≠ .x6) (a28' : r ≠ .x28) : e.getReg r = s.getReg r := by
      rw [eRegs, dRegs r a6', cRegs, regsAB r a28']
    apply finish e [] 0 ePC ((eRegs .x6).trans d6) (by simpa using (keep .x21 (by decide) (by decide)).trans target)
      (by simpa using (keep .x14 (by decide) (by decide)).trans path) ?_ ?_
      (cap_writes_empty s e dest memE)
      (by rw [pair_frontier_cases groups node marked, L, R]; rfl) rfl _
      ((((run1.next run2).next run3).next run4).next run5) (by simp [L, R])
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide)
    · intro q _
      exact getMem_congr memE q
  · -- only the left leaf is marked: emit the right leaf
    have value : a.getReg .x28 = 1#64 := by rw [a28, L, R]; decide
    have bAt : b.pc = BitVec.ofNat 64 (4096+4*(pairWord k+5)) := by rw [bPC, value, a27]; simp; exact targets.1
    obtain ⟨c, run3, cPC, cMem, c6, cRegs⟩ := step_set (w := pairWord k+5) .x6
      (b.getReg .x6 + signExtend12 1) (by omega) bAt (code_of (code 5 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [bRegs, a6, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at c6
    obtain ⟨d, run4, dPC, dMem, d7, dRegs⟩ := step_set (w := pairWord k+6) .x7
      (c.getReg .x6 <<< (5 : BitVec 6).toNat) (by omega) cPC (code_of (code 6 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [c6, cap_shift_five _ rb] at d7
    obtain ⟨e, run5, ePC, eMem, e6, eRegs⟩ := step_set (w := pairWord k+7) .x6
      (d.getReg .x6 >>> (1 : BitVec 6).toNat) (by omega) dPC (code_of (code 7 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [dRegs .x6 (by decide), c6, half.2] at e6
    obtain ⟨f, run6, fPC, fMem, fRegs⟩ := step_jump (off21 (pairWord k+8) (emitWord k+1)) (by omega) ePC
      (code_of (code 8 (by decide)) rfl)
    rw [targets.2.2.2] at fPC
    have eKeep (r : Reg) (a6' : r ≠ .x6) (a7 : r ≠ .x7) (a28' : r ≠ .x28) : f.getReg r = s.getReg r := by
      rw [fRegs, eRegs r a6', dRegs r a7, cRegs r a6', regsAB r a28']
    obtain ⟨t, run, tPC, t21, t14, tRegs, copy, below⟩ := emit_from_add k hk f (2*node+1) dest fPC
      ((fRegs .x7).trans ((eRegs .x7 (by decide)).trans d7))
      ((eKeep .x25 (by decide) (by decide) (by decide)).trans context.heap)
      ((eKeep .x21 (by decide) (by decide) (by decide)).trans target)
      ((eKeep .x14 (by decide) (by decide) (by decide)).trans path) rb separate even
      (by simpa [pair_frontier_cases groups node marked, L, R] using fits)
    have memF : f.mem = s.mem := fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem))))
    apply finish t [2*node+1] 1 tPC ?_ (by simpa using t21) (by simpa using t14) ?_ ?_
      (copy.move memF.symm rfl |>.cap_writes (by unfold MEMORY_BYTES at fits; omega))
      (by rw [pair_frontier_cases groups node marked, L, R]; rfl) rfl _
      (((((run1.next run2).next run3).next run4).next run5).next run6 |>.next run)
      (by simp [L, R]; omega)
    · rw [tRegs .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fRegs, e6]
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        rw [tRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          eKeep _ (by decide) (by decide) (by decide)]
    · intro q low
      rw [below q low, getMem_congr memF]
  · -- only the right leaf is marked: emit the left leaf
    have value : a.getReg .x28 = 256#64 := by rw [a28, L, R]; decide
    have bAt : b.pc = BitVec.ofNat 64 (4096+4*(pairWord k+2)) := by rw [bPC, value, a27]; simp
    obtain ⟨c, run3, cPC, cMem, cRegs⟩ := step_branch (decide (b.getReg .x28 = b.getReg .x27)) 16
      (by omega) bAt (code_of (code 2 (by decide)) rfl) rfl rfl (beq_effect b .x28 .x27 16)
    have cAt : c.pc = BitVec.ofNat 64 (4096+4*(pairWord k+6)) := by
      rw [cPC, bRegs, bRegs, value, a27]; simp; exact targets.2.1
    obtain ⟨d, run4, dPC, dMem, d7, dRegs⟩ := step_set (w := pairWord k+6) .x7
      (c.getReg .x6 <<< (5 : BitVec 6).toNat) (by omega) cAt (code_of (code 6 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [cRegs, bRegs, a6, cap_shift_five _ lb] at d7
    obtain ⟨e, run5, ePC, eMem, e6, eRegs⟩ := step_set (w := pairWord k+7) .x6
      (d.getReg .x6 >>> (1 : BitVec 6).toNat) (by omega) dPC (code_of (code 7 (by decide)) rfl) rfl rfl rfl (by decide)
    rw [dRegs .x6 (by decide), cRegs, bRegs, a6, half.1] at e6
    obtain ⟨f, run6, fPC, fMem, fRegs⟩ := step_jump (off21 (pairWord k+8) (emitWord k+1)) (by omega) ePC
      (code_of (code 8 (by decide)) rfl)
    rw [targets.2.2.2] at fPC
    have eKeep (r : Reg) (a6' : r ≠ .x6) (a7 : r ≠ .x7) (a28' : r ≠ .x28) : f.getReg r = s.getReg r := by
      rw [fRegs, eRegs r a6', dRegs r a7, cRegs, regsAB r a28']
    obtain ⟨t, run, tPC, t21, t14, tRegs, copy, below⟩ := emit_from_add k hk f (2*node) dest fPC
      ((fRegs .x7).trans ((eRegs .x7 (by decide)).trans d7))
      ((eKeep .x25 (by decide) (by decide) (by decide)).trans context.heap)
      ((eKeep .x21 (by decide) (by decide) (by decide)).trans target)
      ((eKeep .x14 (by decide) (by decide) (by decide)).trans path) lb separate even
      (by simpa [pair_frontier_cases groups node marked, L, R] using fits)
    have memF : f.mem = s.mem := fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem))))
    apply finish t [2*node] 1 tPC ?_ (by simpa using t21) (by simpa using t14) ?_ ?_
      (copy.move memF.symm rfl |>.cap_writes (by unfold MEMORY_BYTES at fits; omega))
      (by rw [pair_frontier_cases groups node marked, L, R]; rfl) rfl _
      (((((run1.next run2).next run3).next run4).next run5).next run6 |>.next run)
      (by simp [L, R]; omega)
    · rw [tRegs .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fRegs, e6]
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        rw [tRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          eKeep _ (by decide) (by decide) (by decide)]
    · intro q low
      rw [below q low, getMem_congr memF]
  · simp [L, R] at m

/-! ### Moving between nodes -/

/-- A finished even node steps right: `addi x6,x6,1` falls into `C₀`. -/
theorem walk_right (s : MachineState) (node : Nat) (word : s.getReg .x6 = BitVec.ofNat 64 node)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*rightWord)) :
    ∃ t, RunsOpeningBlock s t 1 ∧ t.pc = chainPC 0 ∧ t.getReg .x6 = BitVec.ofNat 64 (node+1) ∧
      t.mem = s.mem ∧ ∀ r, r ≠ .x6 → t.getReg r = s.getReg r := by
  obtain ⟨t, run, tPC, tMem, t6, tRegs⟩ := step_set (w := rightWord) .x6 (s.getReg .x6 + signExtend12 1)
    (by decide) pc right_code rfl rfl rfl (by decide)
  refine ⟨t, run, tPC, ?_, tMem, tRegs⟩
  rw [t6, word, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

/-- A finished odd node `2·parent+1` climbs to its parent, which is then finished (or, for the
root's parent 0, reaches the exit). -/
theorem walk_climb (s : MachineState) (parent : Nat) (word : s.getReg .x6 = BitVec.ofNat 64 (2*parent+1))
    (pc : s.pc = BitVec.ofNat 64 (4096+4*shiftWord)) (bounded : 2*parent+1 < 512) :
    ∃ t, RunsOpeningBlock s t (if parent = 0 then 5 else if parent % 2 = 1 then 3 else 4) ∧
      t.pc = BitVec.ofNat 64 (4096+4*(if parent = 0 then exitWord else if parent % 2 = 1 then shiftWord else rightWord)) ∧
      t.getReg .x6 = BitVec.ofNat 64 parent ∧ t.mem = s.mem ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → t.getReg r = s.getReg r := by
  have targets := shift_targets
  have code := fun (i : Nat) (hi : i < 5) => shift_at i hi
  obtain ⟨a, run1, aPC, aMem, a6, aRegs⟩ := step_set (w := shiftWord) .x6 (s.getReg .x6 >>> (1 : BitVec 6).toNat)
    (by decide) pc (code_of (code 0 (by decide)) rfl) rfl rfl rfl (by decide)
  rw [word, (half_word parent bounded).2] at a6
  obtain ⟨b, run2, bPC, bMem, b7, bRegs⟩ := step_set (w := shiftWord+1) .x7 (a.getReg .x6 &&& signExtend12 1)
    (by decide) aPC (code_of (code 1 (by decide)) rfl) rfl rfl rfl (by decide)
  rw [a6, show signExtend12 (1 : BitVec 12) = 1#64 from rfl] at b7
  have parity := node_parity_word parent (by omega)
  obtain ⟨c, run3, cPC, cMem, cRegs⟩ := step_branch (!decide (b.getReg .x7 = b.getReg .x0)) (off13 765 763)
    (by decide) bPC (code_of (code 2 (by decide)) rfl) rfl rfl (bne_effect b .x7 .x0 _)
  have b6 : b.getReg .x6 = BitVec.ofNat 64 parent := (bRegs .x6 (by decide)).trans a6
  have keepB (r : Reg) (a6' : r ≠ .x6) (a7 : r ≠ .x7) : b.getReg r = s.getReg r := by
    rw [bRegs r a7, aRegs r a6']
  by_cases odd : parent % 2 = 1
  · have nz : ¬ (b.getReg .x7 = 0#64) := by rw [b7]; intro h; have := parity.mp h; omega
    have nonzero : parent ≠ 0 := by omega
    refine ⟨c, by simpa [nonzero, odd] using run1.next (run2.next run3), ?_, (cRegs .x6).trans b6,
      cMem.trans (bMem.trans aMem), ?_⟩
    · rw [cPC]; simp [nz, odd, nonzero]; exact targets.1
    · intro r a b; rw [cRegs, keepB r a b]
  · have z : b.getReg .x7 = 0#64 := by rw [b7]; exact parity.mpr (by omega)
    have cAt : c.pc = BitVec.ofNat 64 (4096+4*(shiftWord+3)) := by rw [cPC]; simp [z]
    obtain ⟨d, run4, dPC, dMem, dRegs⟩ := step_branch (!decide (c.getReg .x6 = c.getReg .x0)) (off13 766 1338)
      (by decide) cAt (code_of (code 3 (by decide)) rfl) rfl rfl (bne_effect c .x6 .x0 _)
    have c6 : c.getReg .x6 = BitVec.ofNat 64 parent := (cRegs .x6).trans b6
    by_cases zero : parent = 0
    · subst parent
      have dAt : d.pc = BitVec.ofNat 64 (4096+4*(shiftWord+4)) := by rw [dPC, c6]; simp
      obtain ⟨e, run5, ePC, eMem, eRegs⟩ := step_jump (off21 767 769) (by decide) dAt (code_of (code 4 (by decide)) rfl)
      refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using run1.next (run2.next (run3.next (run4.next run5)))
      · rw [ePC, targets.2.2]; simp
      · rw [eRegs, dRegs, c6]
      · rw [eMem, dMem, cMem, bMem, aMem]
      · intro r a b; rw [eRegs, dRegs, cRegs, keepB r a b]
    · have nz : ¬ (BitVec.ofNat 64 parent = 0#64) := by
        intro h; have := nat_address_injective (left := parent) (right := 0) (by omega) (by decide) h; omega
      refine ⟨d, ?_, ?_, (dRegs .x6).trans c6, dMem.trans (cMem.trans (bMem.trans aMem)), ?_⟩
      · simpa [zero, odd] using run1.next (run2.next (run3.next run4))
      · rw [dPC, c6]; simp [nz, zero, odd, targets.2.1]
      · intro r a b; rw [dRegs, cRegs, keepB r a b]

/-! ### The walk -/

theorem fin_parity (k node : Nat) (parity : k = 0 ↔ node % 2 = 1) :
    finWord k = (if node % 2 = 1 then shiftWord else rightWord) := by
  unfold finWord
  by_cases h : k = 0
  · rw [if_pos h, if_pos (parity.mp h)]
  · rw [if_neg h, if_neg (fun odd => h (parity.mpr odd))]

theorem position_moved {groups : List Nat} {before after : MachineState} {node dest : Nat}
    (position : CapPosition groups before node dest)
    (regs : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → after.getReg r = before.getReg r)
    (memory : after.mem = before.mem) (newNode : Nat)
    (nodeWord : after.getReg .x6 = BitVec.ofNat 64 newNode) :
    CapPosition groups after newNode dest := by
  refine ⟨?_, nodeWord, (regs .x21 (by decide) (by decide) (by decide)).trans position.destWord,
    (regs .x14 (by decide) (by decide) (by decide)).trans position.path⟩
  apply context_memory position.context _ memory
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide) (by decide)

/-- An unmarked node: lookup and emission. -/
theorem walk_unmarked (k : Nat) (hk : k < 9) (groups : List Nat)
    (state : MachineState) (node height dest : Nat) (parity : k = 0 ↔ node % 2 = 1) (span : CapSpan node (height+1))
    (position : CapPosition groups state node dest) (pc : state.pc = chainPC k)
    (mark : capIsMarked groups node (height+1) = false)
    (separate : proofBase ≤ dest) (aligned : dest % 2 = 0) (fits : dest+30 ≤ MEMORY_BYTES) :
    ∃ after, RunsOpeningBlock state after (6 + cost30d dest) ∧ Finished after node ∧
      CapPosition groups after node (dest+30) ∧ CapWrites state after dest [node] := by
  have bounded := (cap_span_node node (height+1) span).2
  obtain ⟨b, lookup, bPC, bMem, bRegs⟩ := walk_lookup k hk groups state node height dest span position pc
  rw [mark] at bPC
  simp only [Bool.false_eq_true, ite_false] at bPC
  obtain ⟨t, emit, tPC, t21, t14, tRegs, copy, below⟩ := emit_node k hk b node dest bPC
    ((bRegs .x6 (by decide)).trans position.nodeWord) ((bRegs .x25 (by decide)).trans position.context.heap)
    ((bRegs .x21 (by decide)).trans position.destWord) ((bRegs .x14 (by decide)).trans position.path)
    bounded separate aligned fits
  have keep (r : Reg) (member : r ∈ ([.x25, .x26, .x27, .x20, .x6] : List Reg)) : t.getReg r = state.getReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
      rw [tRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), bRegs _ (by decide)]
  refine ⟨t, ?_, ?_, ⟨?_, (keep .x6 (by simp)).trans position.nodeWord, t21, t14⟩, ?_⟩
  · have total := lookup.next emit
    convert total using 1
    omega
  · unfold Finished; rw [tPC, fin_parity k node parity]
  · apply context_after position.context (fun r member => keep r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢; tauto)) _ separate
    intro q low
    rw [below q low, getMem_congr bMem]
  · exact (copy.move bMem.symm rfl).cap_writes (by unfold MEMORY_BYTES at fits; omega)

/-- The stackless cap cursor emits the recursively specified frontier in left-to-right order.
A subtree of height `height+1` entered at lookup copy `k` (`k = 0` exactly for odd nodes, with
room for its descents) finishes with the cursor on its own root, and only appends its frontier
digests to the proof. -/
theorem cap_walk (groups : List Nat) (height : Nat) : ∀ (state : MachineState) (node dest k : Nat),
    k + height ≤ 8 → (k = 0 ↔ node % 2 = 1) → CapSpan node (height+1) →
    CapPosition groups state node dest → state.pc = chainPC k → proofBase ≤ dest → dest % 2 = 0 →
    dest + 30 * (capFrontierNodes groups node (height+1)).length ≤ MEMORY_BYTES →
    ∃ after, RunsOpeningBlock state after (capSubtreeCycles groups node (height+1) dest) ∧
      Finished after node ∧
      CapPosition groups after node (dest + 30 * (capFrontierNodes groups node (height+1)).length) ∧
      CapWrites state after dest (capFrontierNodes groups node (height+1)) := by
  induction height with
  | zero =>
    intro state node dest k room parity span position pc separate aligned fits
    have hk : k < 9 := by omega
    cases mark : capIsMarked groups node 1
    · have small : dest+30 ≤ MEMORY_BYTES := by simpa [frontier_succ, mark] using fits
      simpa [capSubtreeCycles, frontier_succ, mark] using
        walk_unmarked k hk groups state node 0 dest parity span position pc mark separate aligned small
    · obtain ⟨b, lookup, bPC, bMem, bRegs⟩ := walk_lookup k hk groups state node 0 dest span position pc
      rw [mark] at bPC
      simp only [ite_true] at bPC
      obtain ⟨d, dispatch, dPC, d6, dMem, dRegs⟩ := walk_dispatch k hk b node 0 span
        ((bRegs .x6 (by decide)).trans position.nodeWord)
        ((bRegs .x27 (by decide)).trans position.context.capLeavesWord) bPC
      simp only [ite_true] at dPC
      have context : CapContext groups d := by
        apply context_memory position.context _ (dMem.trans bMem)
        intro r member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> rw [dRegs _ (by decide), bRegs _ (by decide)]
      obtain ⟨t, pair, tPC, tPos, writes⟩ := walk_pair k hk groups d node dest span mark context d6
        ((dRegs .x21 (by decide)).trans ((bRegs .x21 (by decide)).trans position.destWord))
        ((dRegs .x14 (by decide)).trans ((bRegs .x14 (by decide)).trans position.path)) dPC separate aligned fits
      refine ⟨t, ?_, ?_, tPos, writes.move (dMem.trans bMem).symm rfl⟩
      · have total := (lookup.next dispatch).next pair
        simp only [capSubtreeCycles, mark, ite_true]
        convert total using 1
        split <;> omega
      · unfold Finished; rw [tPC, fin_parity k node parity]
  | succ height ih =>
    intro state node dest k room parity span position pc separate aligned fits
    have hk : k < 9 := by omega
    cases mark : capIsMarked groups node (height+2)
    · have small : dest+30 ≤ MEMORY_BYTES := by simpa [frontier_succ, mark] using fits
      simpa [capSubtreeCycles, frontier_succ, mark] using
        walk_unmarked k hk groups state node (height+1) dest parity span position pc mark separate aligned small
    · let left := capFrontierNodes groups (2*node) (height+1)
      let right := capFrontierNodes groups (2*node+1) (height+1)
      let midway := dest + 30*left.length
      have shape : capFrontierNodes groups node (height+1+1) = left ++ right := by
        rw [frontier_succ, if_pos mark]
      have allFits : dest + 30 * (left ++ right).length ≤ MEMORY_BYTES := by rw [← shape]; exact fits
      have leftFits : dest + 30 * left.length ≤ MEMORY_BYTES := by
        simp only [List.length_append, Nat.mul_add] at allFits
        omega
      have rightFits : midway + 30 * right.length ≤ MEMORY_BYTES := by
        simp only [midway, List.length_append, Nat.mul_add] at *
        omega
      have ⟨positive, bounded⟩ := cap_span_node node (height+1+1) span
      obtain ⟨leftSpan, rightSpan⟩ := cap_span_children node (height+1) span
      obtain ⟨b, lookup, bPC, bMem, bRegs⟩ := walk_lookup k hk groups state node (height+1) dest span position pc
      rw [mark] at bPC
      simp only [ite_true] at bPC
      obtain ⟨d, dispatch, dPC, d6, dMem, dRegs⟩ := walk_dispatch k hk b node (height+1) span
        ((bRegs .x6 (by decide)).trans position.nodeWord)
        ((bRegs .x27 (by decide)).trans position.context.capLeavesWord) bPC
      simp only [Nat.add_one_ne_zero, ite_false] at dPC
      have leftPos : CapPosition groups d (2*node) dest :=
        position_moved position (fun r a _ c => (dRegs r a).trans (bRegs r c)) (dMem.trans bMem) _ d6
      obtain ⟨leftEnd, ranLeft, leftDone, fromLeft, leftBytes⟩ :=
        ih d (2*node) dest (k+1) (by omega) (by omega) leftSpan leftPos dPC separate aligned leftFits
      have leftAt : leftEnd.pc = BitVec.ofNat 64 (4096+4*rightWord) := by
        unfold Finished at leftDone; rw [leftDone, if_neg (by omega)]
      obtain ⟨rightStart, across, rightPC, right6, rightMem, rightRegs⟩ :=
        walk_right leftEnd (2*node) fromLeft.nodeWord leftAt
      have rightPos : CapPosition groups rightStart (2*node+1) midway :=
        position_moved fromLeft (fun r a _ _ => rightRegs r a) rightMem _ right6
      obtain ⟨rightEnd, ranRight, rightDone, fromRight, rightBytes⟩ :=
        ih rightStart (2*node+1) midway 0 (by omega) (by omega) rightSpan rightPos rightPC
          (by unfold midway; omega) (by unfold midway; omega) rightFits
      have rightAt : rightEnd.pc = BitVec.ofNat 64 (4096+4*shiftWord) := by
        unfold Finished at rightDone; rw [rightDone, if_pos (by omega)]
      obtain ⟨upEnd, up, upPC, up6, upMem, upRegs⟩ :=
        walk_climb rightEnd node fromRight.nodeWord rightAt (cap_span_node _ _ rightSpan).2
      have nonzero : node ≠ 0 := by omega
      have finalPos : CapPosition groups upEnd node (midway + 30*right.length) :=
        position_moved fromRight (fun r a b _ => upRegs r a b) upMem _ up6
      have leftWrites : CapWrites state rightStart dest left :=
        leftBytes.move ((dMem.trans bMem).symm) rightMem
      have rightWrites : CapWrites rightStart upEnd midway right := rightBytes.move rfl upMem
      have bytes := leftWrites.join rightWrites separate
        (cap_frontier_nodes_small groups _ _ rightSpan) allFits
      have trace := ((((lookup.next dispatch).next ranLeft).next across).next ranRight).next up
      refine ⟨upEnd, ?_, ?_, ?_, ?_⟩
      · simp only [capSubtreeCycles, mark, ite_true]
        convert trace using 1
        simp only [nonzero, ite_false, midway, left]
        split <;> omega
      · unfold Finished; rw [upPC, if_neg nonzero]
      · rw [shape]
        simpa only [List.length_append, Nat.mul_add, ← Nat.add_assoc, midway] using finalPos
      · rw [shape]; exact bytes

theorem cap_subtree (groups : List Nat) (state : MachineState) (dest : Nat)
    (position : CapPosition groups state 1 dest) (pc : state.pc = chainPC 0)
    (separate : proofBase ≤ dest) (aligned : dest % 2 = 0)
    (fits : dest+30*(capFrontierNodes groups 1 8).length ≤ MEMORY_BYTES) :
    ∃ after, RunsOpeningBlock state after (capSubtreeCycles groups 1 8 dest) ∧
      Finished after 1 ∧
      CapPosition groups after 1 (dest+30*(capFrontierNodes groups 1 8).length) ∧
      CapWrites state after dest (capFrontierNodes groups 1 8) :=
  cap_walk groups 7 state 1 dest 0 (by omega) (by decide) QOpening.cap_span_root position pc separate aligned fits

end TwoPermutationPrototype.QuadOpening
